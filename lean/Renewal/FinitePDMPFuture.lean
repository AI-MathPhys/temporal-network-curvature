import Renewal.FinitePDMPPhysicalRestart

/-!
# Finite future laws of a homogeneous candidate skeleton

The Ionescu--Tulcea continuation kernel from a finite history has the expected
homogeneous semigroup marginal at every finite future offset.
-/

open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {S : Type*} [MeasurableSpace S]

set_option maxHeartbeats 800000 in
/-- Mapping the partial trajectory from time `n` through `n + m` to its last
coordinate is exactly the `m`th power of the homogeneous kernel applied to the
last state of the supplied history. -/
theorem homogeneousPartialTraj_map_last_add_eq_pow
    (K : Kernel S S) [IsMarkovKernel K] (n m : ℕ) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let current : ((i : Finset.Iic n) → S) → S :=
      fun history => history ⟨n, by simp⟩
    (Kernel.partialTraj (X := fun _ : ℕ => S) kappa n (n + m)).map
        (fun history => history ⟨n + m, by simp⟩) =
      (K ^ m) ∘ₖ Kernel.deterministic current (by fun_prop) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  induction m with
  | zero =>
      simp only [Nat.add_zero, pow_zero, Kernel.partialTraj_self]
      rw [Kernel.id_map]
      exact (Kernel.id_comp _).symm
  | succ m ih =>
      rw [Nat.add_succ]
      simp only [Nat.succ_eq_add_one]
      rw [Kernel.partialTraj_succ_eq_comp (X := fun _ : ℕ => S) (κ := kappa)
        (Nat.le_add_right n m)]
      rw [Kernel.map_comp]
      rw [Kernel.map_partialTraj_succ_self]
      rw [show kappa (n + m) =
          K ∘ₖ Kernel.deterministic
            (fun history : ((i : Finset.Iic (n + m)) → S) =>
              history ⟨n + m, by simp⟩) (by fun_prop) by
        dsimp [kappa]
        unfold homogeneousHistoryKernel
        rw [Kernel.comp_deterministic_eq_comap]]
      rw [Kernel.comp_assoc]
      rw [Kernel.deterministic_comp_eq_map]
      rw [ih]
      rw [← Kernel.comp_assoc]
      have hpow : K ∘ₖ (K ^ m) = K ^ (m + 1) := by
        change K * K ^ m = K ^ (m + 1)
        exact (pow_succ' K m).symm
      rw [hpow]

/-- Every finite coordinate of the full Ionescu--Tulcea continuation kernel
from a history through `n` has the corresponding homogeneous semigroup law. -/
theorem homogeneousTraj_map_add_eq_pow
    (K : Kernel S S) [IsMarkovKernel K] (n m : ℕ) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let _ : ∀ k, IsMarkovKernel (kappa k) :=
      fun k => homogeneousHistoryKernel_isMarkov K k
    let current : ((i : Finset.Iic n) → S) → S :=
      fun history => history ⟨n, by simp⟩
    (Kernel.traj (X := fun _ : ℕ => S) kappa n).map
        (fun path => path (n + m)) =
      (K ^ m) ∘ₖ Kernel.deterministic current (by fun_prop) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let evalLast : ((i : Finset.Iic (n + m)) → S) → S :=
    fun history => history ⟨n + m, by simp⟩
  change (Kernel.traj (X := fun _ : ℕ => S) kappa n).map
      (evalLast ∘ Preorder.frestrictLe (n + m)) = _
  rw [Kernel.map_comp_right _ (Preorder.measurable_frestrictLe (n + m))
    (measurable_pi_apply ⟨n + m, by simp⟩)]
  rw [Kernel.traj_map_frestrictLe]
  exact homogeneousPartialTraj_map_last_add_eq_pow K n m

set_option maxHeartbeats 800000 in
/-- Composing the full continuation kernel at deterministic index `n` with
the actual finite-history law through `n` reconstructs the entire original
trajectory measure.  This is the measure-valued deterministic-index future
disintegration, not merely a collection of coordinate marginals. -/
theorem homogeneousTrajectoryMeasureFrom_comp_traj
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let _ : ∀ k, IsMarkovKernel (kappa k) :=
      fun k => homogeneousHistoryKernel_isMarkov K k
    let mu := homogeneousTrajectoryMeasureFrom K initial
    (Kernel.traj (X := fun _ : ℕ => S) kappa n) ∘ₘ
        (mu.map (Preorder.frestrictLe n)) = mu := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let initialHistory : Measure ((i : Finset.Iic 0) → S) :=
    initial.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S)).symm
  change (Kernel.traj (X := fun _ : ℕ => S) kappa n) ∘ₘ
      (((Kernel.traj (X := fun _ : ℕ => S) kappa 0) ∘ₘ initialHistory).map
        (Preorder.frestrictLe n)) =
    (Kernel.traj (X := fun _ : ℕ => S) kappa 0) ∘ₘ initialHistory
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe n)]
  rw [Kernel.traj_map_frestrictLe]
  rw [Measure.comp_assoc]
  have htraj :
      Kernel.traj (X := fun _ : ℕ => S) kappa n ∘ₖ
          Kernel.partialTraj (X := fun _ : ℕ => S) kappa 0 n =
        Kernel.traj (X := fun _ : ℕ => S) kappa 0 :=
    Kernel.traj_comp_partialTraj (X := fun _ : ℕ => S) (κ := kappa)
      (a := 0) (b := n) (Nat.zero_le n)
  have hcoe :
      ((Kernel.traj (X := fun _ : ℕ => S) kappa n ∘ₖ
          Kernel.partialTraj (X := fun _ : ℕ => S) kappa 0 n :
            Kernel ((i : Finset.Iic 0) → S) (ℕ → S)) :
          ((i : Finset.Iic 0) → S) → Measure (ℕ → S)) =
        (Kernel.traj (X := fun _ : ℕ => S) kappa 0 :
          ((i : Finset.Iic 0) → S) → Measure (ℕ → S)) :=
    congrArg DFunLike.coe htraj
  rw [hcoe]

/-- Joint finite-history/full-future disintegration.  The continuation kernel
preserves the supplied history through `n` almost surely, so arbitrary
measurable targets depending simultaneously on that history and the complete
future path disintegrate against `Kernel.traj`. -/
theorem homogeneousTrajectoryMeasureFrom_historyDependent_future
    [MeasurableSingletonClass S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ)
    (target : Set (((i : Finset.Iic n) → S) × (ℕ → S)))
    (htarget : MeasurableSet target) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let _ : ∀ k, IsMarkovKernel (kappa k) :=
      fun k => homogeneousHistoryKernel_isMarkov K k
    let mu := homogeneousTrajectoryMeasureFrom K initial
    mu {path | (Preorder.frestrictLe n path, path) ∈ target} =
      ∫⁻ history,
        (Kernel.traj (X := fun _ : ℕ => S) kappa n) history
          (Prod.mk history ⁻¹' target)
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let mu := homogeneousTrajectoryMeasureFrom K initial
  let continuation := Kernel.traj (X := fun _ : ℕ => S) kappa n
  have hreconstruct : continuation ∘ₘ
      (mu.map (Preorder.frestrictLe n)) = mu := by
    exact homogeneousTrajectoryMeasureFrom_comp_traj K initial n
  have hpathTarget : MeasurableSet
      {path : ℕ → S | (Preorder.frestrictLe n path, path) ∈ target} :=
    htarget.preimage
      ((Preorder.measurable_frestrictLe n).prodMk measurable_id)
  change mu {path | (Preorder.frestrictLe n path, path) ∈ target} =
    ∫⁻ history, continuation history (Prod.mk history ⁻¹' target)
      ∂(mu.map (Preorder.frestrictLe n))
  rw (config := { occs := .pos [1] }) [← hreconstruct]
  rw [Measure.bind_apply hpathTarget (Kernel.aemeasurable continuation)]
  apply lintegral_congr
  intro history
  have hhistoryMap :
      (continuation history).map (Preorder.frestrictLe n) =
        Measure.dirac history := by
    rw [← Kernel.map_apply _ (Preorder.measurable_frestrictLe n)]
    rw [Kernel.traj_map_frestrictLe]
    rw [Kernel.partialTraj_self, Kernel.id_apply]
  have hpast : ∀ᵐ path ∂continuation history,
      Preorder.frestrictLe n path = history := by
    have heqMeas : MeasurableSet
        {past : ((i : Finset.Iic n) → S) | past = history} := by
      rw [Set.setOf_eq_eq_singleton]
      exact measurableSet_singleton history
    have hmapAE : ∀ᵐ past ∂
        (continuation history).map (Preorder.frestrictLe n),
        past = history := by
      rw [hhistoryMap]
      exact (ae_dirac_iff heqMeas).2 rfl
    exact (ae_map_iff
      (Preorder.measurable_frestrictLe n).aemeasurable
      heqMeas).1 hmapAE
  apply measure_congr
  filter_upwards [hpast] with path hpath
  apply propext
  change ((Preorder.frestrictLe n path, path) ∈ target) ↔
    ((history, path) ∈ target)
  rw [hpath]

/-- On an arbitrary measurable event determined by the history through `n`,
the complete path law is obtained by integrating the full continuation kernel
over the restricted history law. -/
theorem homogeneousTrajectoryMeasureFrom_adaptedAtom_future
    [MeasurableSingletonClass S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ)
    (historyEvent : Set ((i : Finset.Iic n) → S))
    (hhistory : MeasurableSet historyEvent)
    (target : Set (ℕ → S)) (htarget : MeasurableSet target) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let _ : ∀ k, IsMarkovKernel (kappa k) :=
      fun k => homogeneousHistoryKernel_isMarkov K k
    let mu := homogeneousTrajectoryMeasureFrom K initial
    mu ({path | Preorder.frestrictLe n path ∈ historyEvent} ∩ target) =
      ∫⁻ history in historyEvent,
        (Kernel.traj (X := fun _ : ℕ => S) kappa n) history target
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let mu := homogeneousTrajectoryMeasureFrom K initial
  let continuation := Kernel.traj (X := fun _ : ℕ => S) kappa n
  let pairTarget : Set (((i : Finset.Iic n) → S) × (ℕ → S)) :=
    historyEvent ×ˢ target
  have hpairTarget : MeasurableSet pairTarget := hhistory.prod htarget
  have hgeneral :=
    homogeneousTrajectoryMeasureFrom_historyDependent_future K initial n
      pairTarget hpairTarget
  change mu ({path | Preorder.frestrictLe n path ∈ historyEvent} ∩ target) =
    ∫⁻ history in historyEvent, continuation history target
      ∂(mu.map (Preorder.frestrictLe n))
  calc
    mu ({path | Preorder.frestrictLe n path ∈ historyEvent} ∩ target) =
        ∫⁻ history, continuation history
          (Prod.mk history ⁻¹' pairTarget)
          ∂(mu.map (Preorder.frestrictLe n)) := by
            simpa [pairTarget] using hgeneral
    _ = ∫⁻ history in historyEvent, continuation history target
          ∂(mu.map (Preorder.frestrictLe n)) := by
      rw [← lintegral_indicator hhistory]
      apply lintegral_congr
      intro history
      by_cases hmem : history ∈ historyEvent
      · rw [Set.indicator_of_mem hmem]
        congr 1
        ext path
        simp [pairTarget, hmem]
      · have hfiber : Prod.mk history ⁻¹' pairTarget = ∅ := by
          ext path
          simp [pairTarget, hmem]
        rw [hfiber]
        simp [hmem]

/-- Whole-future strong-Markov disintegration for the homogeneous candidate
skeleton at an adapted natural-valued stopping index.  Unlike the earlier
next-state theorem, the target may be any measurable event of the complete
trajectory. -/
theorem homogeneousTrajectoryMeasureFrom_stoppingIndex_future
    [MeasurableSingletonClass S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial]
    (stop : (ℕ → S) → ℕ)
    (historyEvent : (n : ℕ) → Set ((i : Finset.Iic n) → S))
    (hhistory : ∀ n, MeasurableSet (historyEvent n))
    (hstop : ∀ n,
      {path : ℕ → S | stop path = n} =
        {path : ℕ → S |
          Preorder.frestrictLe n path ∈ historyEvent n})
    (target : Set (ℕ → S)) (htarget : MeasurableSet target) :
    let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
      fun k => homogeneousHistoryKernel K k
    let _ : ∀ k, IsMarkovKernel (kappa k) :=
      fun k => homogeneousHistoryKernel_isMarkov K k
    let mu := homogeneousTrajectoryMeasureFrom K initial
    mu target =
      ∑' n : ℕ, ∫⁻ history in historyEvent n,
        (Kernel.traj (X := fun _ : ℕ => S) kappa n) history target
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let mu := homogeneousTrajectoryMeasureFrom K initial
  let atom : ℕ → Set (ℕ → S) := fun n =>
    {path | stop path = n} ∩ target
  have hatomMeasurable (n : ℕ) : MeasurableSet (atom n) := by
    rw [show atom n =
        {path : ℕ → S | Preorder.frestrictLe n path ∈ historyEvent n} ∩
          target by rw [← hstop n]]
    exact ((hhistory n).preimage (Preorder.measurable_frestrictLe n)).inter
      htarget
  have hatomDisjoint : Pairwise (fun i j => Disjoint (atom i) (atom j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro path hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hunion : target = ⋃ n, atom n := by
    ext path
    constructor
    · intro hpath
      exact Set.mem_iUnion.2 ⟨stop path, rfl, hpath⟩
    · intro hpath
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hpath
      exact hn.2
  rw (config := { occs := .pos [1] }) [hunion]
  rw [measure_iUnion hatomDisjoint hatomMeasurable]
  apply tsum_congr
  intro n
  change mu (atom n) =
    ∫⁻ history in historyEvent n,
      (Kernel.traj (X := fun _ : ℕ => S) kappa n) history target
      ∂(mu.map (Preorder.frestrictLe n))
  rw [show atom n =
      {path : ℕ → S | Preorder.frestrictLe n path ∈ historyEvent n} ∩
        target by rw [← hstop n]]
  exact homogeneousTrajectoryMeasureFrom_adaptedAtom_future K initial n
    (historyEvent n) (hhistory n) target htarget

end

end Renewal.FinitePDMP
