import Renewal.FinitePDMP

/-!
# Product-clock law for the bounded finite renewal PDMP

This module identifies the complete inter-candidate gap process of the timed
Ionescu--Tulcea construction with the canonical infinite product of rate-`Λ`
exponential laws.  It then identifies physical timestamps with cumulative
gap sums and transfers local finiteness to the actual timed trajectory law.
All equalities are equalities of kernel-checked probability measures.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

variable {V : Type*}

section GenericClock

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def transitionObservable (g : S → S → T) (path : ℕ → S) (n : ℕ) : T :=
  g (path n) (path (n + 1))

theorem measurable_transitionObservable
    (g : S → S → T) (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun path : ℕ → S => transitionObservable g path n) := by
  unfold transitionObservable
  change Measurable (fun path : ℕ → S =>
    Function.uncurry g (path n, path (n + 1)))
  exact hg.comp <|
    Measurable.prodMk (measurable_pi_apply n) (measurable_pi_apply (n + 1))

theorem homogeneousTrajectoryMeasure_transition_prefix
    (K : Kernel S S) [IsMarkovKernel K] (initial : S)
    (g : S → S → T) (hg : Measurable (Function.uncurry g))
    (nu : Measure T) [IsProbabilityMeasure nu]
    (hmap : ∀ state, (K state).map (g state) = nu)
    (t : ℕ → Set T) (ht : ∀ i, MeasurableSet (t i)) (n : ℕ) :
    homogeneousTrajectoryMeasure K initial
        {path | ∀ i ∈ Finset.range n, transitionObservable g path i ∈ t i} =
      ∏ i ∈ Finset.range n, nu (t i) := by
  let mu := homogeneousTrajectoryMeasure K initial
  let E : ℕ → Set (ℕ → S) := fun k =>
    {path | ∀ i ∈ Finset.range k, transitionObservable g path i ∈ t i}
  have hE : ∀ k, MeasurableSet (E k) := by
    intro k
    dsimp [E]
    rw [show {path : ℕ → S | ∀ i ∈ Finset.range k,
        transitionObservable g path i ∈ t i} =
        ⋂ i ∈ Finset.range k,
          (fun path : ℕ → S => transitionObservable g path i) ⁻¹' t i by
      ext path
      simp]
    exact Finset.measurableSet_biInter (Finset.range k) fun i _ =>
      (ht i).preimage (measurable_transitionObservable g hg i)
  induction n with
  | zero => simp
  | succ n ih =>
      let last : Finset.Iic n := ⟨n, by simp⟩
      let A : Set ((i : Finset.Iic n) → S) :=
        {history | ∀ i : Finset.range n,
          g (history ⟨i, Finset.mem_Iic.mpr <|
                Nat.le_of_lt (Finset.mem_range.mp i.property)⟩)
              (history ⟨i + 1, Finset.mem_Iic.mpr <| by
                have := Finset.mem_range.mp i.property
                omega⟩) ∈ t i}
      let Q : Set (((i : Finset.Iic n) → S) × S) :=
        {pair | pair.1 ∈ A ∧ g (pair.1 last) pair.2 ∈ t n}
      have hA : MeasurableSet A := by
        dsimp [A]
        rw [show {history : (i : Finset.Iic n) → S | ∀ i : Finset.range n,
              g (history ⟨i, Finset.mem_Iic.mpr <|
                    Nat.le_of_lt (Finset.mem_range.mp i.property)⟩)
                  (history ⟨i + 1, Finset.mem_Iic.mpr <| by
                    have := Finset.mem_range.mp i.property
                    omega⟩) ∈ t i} =
            ⋂ i : Finset.range n,
              (fun history : (i : Finset.Iic n) → S =>
                g (history ⟨i, Finset.mem_Iic.mpr <|
                      Nat.le_of_lt (Finset.mem_range.mp i.property)⟩)
                    (history ⟨i + 1, Finset.mem_Iic.mpr <| by
                      have := Finset.mem_range.mp i.property
                      omega⟩)) ⁻¹' t i by
          ext history
          simp]
        apply MeasurableSet.iInter
        intro i
        apply (ht i).preimage
        change Measurable (fun history : (i : Finset.Iic n) → S =>
          Function.uncurry g
            (history ⟨i, Finset.mem_Iic.mpr <|
                Nat.le_of_lt (Finset.mem_range.mp i.property)⟩,
              history ⟨i + 1, Finset.mem_Iic.mpr <| by
                have := Finset.mem_range.mp i.property
                omega⟩))
        exact hg.comp <|
          Measurable.prodMk
            (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr <|
              Nat.le_of_lt (Finset.mem_range.mp i.property)⟩ : Finset.Iic n))
            (measurable_pi_apply (⟨i + 1, Finset.mem_Iic.mpr <| by
              have := Finset.mem_range.mp i.property
              omega⟩ : Finset.Iic n))
      have hQ : MeasurableSet Q := by
        exact hA.preimage measurable_fst |>.inter <|
          (ht n).preimage <| hg.comp <| Measurable.prodMk
            ((measurable_pi_apply last).comp measurable_fst) measurable_snd
      letI (k : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K k) :=
        homogeneousHistoryKernel_isMarkov K k
      have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => S) (μ₀ := Measure.dirac initial)
        (κ := fun k => homogeneousHistoryKernel K k) (a := n)
      change mu (E (n + 1)) = _
      have hpre :
          (fun path : ℕ → S => (Preorder.frestrictLe n path, path (n + 1))) ⁻¹' Q =
            E (n + 1) := by
        ext path
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Q, A, E,
          transitionObservable, Finset.mem_range, Preorder.frestrictLe_apply]
        constructor
        · rintro ⟨hprev, hnext⟩ i hi
          by_cases hin : i = n
          · subst i
            simpa [last] using hnext
          · exact hprev ⟨i, Finset.mem_range.mpr (by omega)⟩
        · intro hall
          exact ⟨(fun i => hall i (by
            have := Finset.mem_range.mp i.property
            omega)), by simpa [last] using hall n (by omega)⟩
      calc
        mu (E (n + 1)) =
            (mu.map (fun path : ℕ → S =>
              (Preorder.frestrictLe n path, path (n + 1)))) Q := by
                rw [Measure.map_apply (by fun_prop) hQ, hpre]
        _ = (mu.map (Preorder.frestrictLe n) ⊗ₘ
              homogeneousHistoryKernel K n) Q := by
                simpa [mu, homogeneousTrajectoryMeasure] using congrArg (fun m => m Q) hpair.symm
        _ = ∫⁻ history, (homogeneousHistoryKernel K n) history
              (Prod.mk history ⁻¹' Q) ∂(mu.map (Preorder.frestrictLe n)) := by
                rw [Measure.compProd_apply hQ]
        _ = nu (t n) * mu (E n) := by
          have hfiber : ∀ history : (i : Finset.Iic n) → S,
              (homogeneousHistoryKernel K n) history (Prod.mk history ⁻¹' Q) =
                A.indicator (fun _ => nu (t n)) history := by
            intro history
            by_cases hhistory : history ∈ A
            · rw [Set.indicator_of_mem hhistory]
              have hset : Prod.mk history ⁻¹' Q =
                  g (history last) ⁻¹' t n := by
                ext next
                simp [Q, hhistory]
              rw [hset, ← Measure.map_apply (by
                exact hg.comp (measurable_const.prodMk measurable_id)) (ht n)]
              change (Measure.map (g (history last)) (K (history last))) (t n) = nu (t n)
              rw [hmap (history last)]
            · rw [Set.indicator_of_notMem hhistory]
              have hset : Prod.mk history ⁻¹' Q = ∅ := by
                ext next
                simp [Q, hhistory]
              simp [hset]
          simp_rw [hfiber]
          rw [lintegral_indicator hA]
          rw [setLIntegral_const]
          have hpreA : Preorder.frestrictLe n ⁻¹' A = E n := by
            ext path
            simp [A, E, transitionObservable, Preorder.frestrictLe_apply]
          rw [Measure.map_apply (by fun_prop) hA, hpreA]
        _ = ∏ i ∈ Finset.range (n + 1), nu (t i) := by
          rw [ih]
          simp [Finset.prod_range_succ, mul_comm]

theorem homogeneousTrajectoryMeasure_transition_law
    (K : Kernel S S) [IsMarkovKernel K] (initial : S)
    (g : S → S → T) (hg : Measurable (Function.uncurry g))
    (nu : Measure T) [IsProbabilityMeasure nu]
    (hmap : ∀ state, (K state).map (g state) = nu) :
    (homogeneousTrajectoryMeasure K initial).map
        (fun path n => transitionObservable g path n) =
      Measure.infinitePi (fun _ : ℕ => nu) := by
  apply Measure.eq_infinitePi (μ := fun _ : ℕ => nu)
  intro s t ht
  let N := (s.sup id).succ
  let t' : ℕ → Set T := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    simp only [t']
    split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  have hsN : s ⊆ Finset.range N := by
    simpa [N] using Finset.subset_range_sup_succ s
  have hset :
      (fun path : ℕ → S => fun n => transitionObservable g path n) ⁻¹' Set.pi s t =
        {path | ∀ i ∈ Finset.range N, transitionObservable g path i ∈ t' i} := by
    ext path
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_setOf_eq]
    constructor
    · intro hs i hi
      by_cases his : i ∈ s
      · simpa [t', his] using hs i his
      · simp [t', his]
    · intro hN i his
      have hiN := hsN his
      have hi := hN i hiN
      change transitionObservable g path i ∈ (if i ∈ s then t i else Set.univ) at hi
      have his' : i ∈ s := by simpa using his
      rw [if_pos his'] at hi
      exact hi
  rw [Measure.map_apply]
  · rw [hset, homogeneousTrajectoryMeasure_transition_prefix K initial g hg nu hmap t' ht' N]
    have hprod :
        ∏ i ∈ Finset.range N, nu (t' i) = ∏ i ∈ s, nu (t i) := by
      have houtside : ∀ i ∈ Finset.range N, i ∉ s → nu (t' i) = 1 := by
        intro i _ his
        simp [t', his]
      calc
        ∏ i ∈ Finset.range N, nu (t' i) = ∏ i ∈ s, nu (t' i) :=
          (Finset.prod_subset hsN houtside).symm
        _ = ∏ i ∈ s, nu (t i) := by
          apply Finset.prod_congr rfl
          intro i his
          simp [t', his]
    exact hprod
  · exact measurable_pi_iff.2 fun n => measurable_transitionObservable g hg n
  · exact MeasurableSet.pi s.countable_toSet fun i _ => ht i

theorem homogeneousTrajectoryMeasure_map_zero
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) :
    (homogeneousTrajectoryMeasure K initial).map (fun path : ℕ → S => path 0) =
      Measure.dirac initial := by
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  have hhist :
      (homogeneousTrajectoryMeasure K initial).map (Preorder.frestrictLe 0) =
        (Measure.dirac initial).map (MeasurableEquiv.piUnique _).symm := by
    unfold homogeneousTrajectoryMeasure
    change (Kernel.trajMeasure (X := fun _ => S) (Measure.dirac initial) kappa).map
        (Preorder.frestrictLe 0) = _
    unfold Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have hcomp :
      (fun history : (i : Finset.Iic 0) → S => history ⟨0, by simp⟩) ∘
          Preorder.frestrictLe 0 =
        (fun path : ℕ → S => path 0) := by
    rfl
  let zeroIndex : Finset.Iic 0 := ⟨0, by simp⟩
  let eval0 : ((i : Finset.Iic 0) → S) → S := fun history => history zeroIndex
  have heval0 : Measurable eval0 := measurable_pi_apply zeroIndex
  calc
    (homogeneousTrajectoryMeasure K initial).map (fun path : ℕ → S => path 0) =
        (homogeneousTrajectoryMeasure K initial).map
          (eval0 ∘ Preorder.frestrictLe 0) := by rw [hcomp]
    _ = ((homogeneousTrajectoryMeasure K initial).map
          (Preorder.frestrictLe 0)).map eval0 := by
        exact (Measure.map_map heval0 (by fun_prop)).symm
    _ = ((Measure.dirac initial).map
          (MeasurableEquiv.piUnique _).symm).map eval0 := by rw [hhist]
    _ = Measure.dirac initial := by
      rw [Measure.map_map heval0 (by fun_prop)]
      convert (Measure.map_id : (Measure.dirac initial).map id = Measure.dirac initial) using 1

/-- Homogeneous trajectory law initialized from an arbitrary measure. -/
noncomputable def homogeneousTrajectoryMeasureFrom
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S) :
    Measure (ℕ → S) := by
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  exact Kernel.trajMeasure (X := fun _ => S) initial kappa

theorem homogeneousTrajectoryMeasureFrom_isProbability
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] :
    IsProbabilityMeasure (homogeneousTrajectoryMeasureFrom K initial) := by
  unfold homogeneousTrajectoryMeasureFrom
  letI (k : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K k) :=
    homogeneousHistoryKernel_isMarkov K k
  infer_instance

noncomputable instance instIsProbabilityMeasureHomogeneousTrajectoryFrom
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] :
    IsProbabilityMeasure (homogeneousTrajectoryMeasureFrom K initial) :=
  homogeneousTrajectoryMeasureFrom_isProbability K initial

set_option maxHeartbeats 800000 in
/-- A transition observable whose one-step law is independent of the current
state remains an iid product sequence when the initial state is itself
random.  This distributed-initial version is the product-clock input needed
for nonlinear renewal trajectories initialized by an age density. -/
theorem homogeneousTrajectoryMeasureFrom_transition_law
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial]
    (g : S → S → T) (hg : Measurable (Function.uncurry g))
    (nu : Measure T) [IsProbabilityMeasure nu]
    (hmap : ∀ state, (K state).map (g state) = nu) :
    (homogeneousTrajectoryMeasureFrom K initial).map
        (fun path n => transitionObservable g path n) =
      Measure.infinitePi (fun _ : ℕ => nu) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let observable : (ℕ → S) → (ℕ → T) :=
    fun path n => transitionObservable g path n
  have hobservable : Measurable observable :=
    measurable_pi_iff.2 fun n => measurable_transitionObservable g hg n
  have hpoint (history : (i : Finset.Iic 0) → S) :
      ((Kernel.traj κ 0) history).map observable =
        Measure.infinitePi (fun _ : ℕ => nu) := by
    let zeroIndex : Finset.Iic 0 := ⟨0, by simp⟩
    let state : S := history zeroIndex
    have hhistory :
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S)).symm state =
          history := by
      funext i
      have hi : i = zeroIndex := Subsingleton.elim _ _
      subst i
      rfl
    have htraj : homogeneousTrajectoryMeasure K state =
        (Kernel.traj κ 0) history := by
      unfold homogeneousTrajectoryMeasure Kernel.trajMeasure
      rw [Measure.map_dirac' (by fun_prop)]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
      simpa [κ] using congrArg (fun h => (Kernel.traj κ 0 h) s) hhistory
    have hfixed := homogeneousTrajectoryMeasure_transition_law K state g hg
      nu hmap
    rw [htraj] at hfixed
    simpa [observable] using hfixed
  let initialHistory : Measure ((i : Finset.Iic 0) → S) :=
    initial.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S)).symm
  letI : IsProbabilityMeasure initialHistory :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  unfold homogeneousTrajectoryMeasureFrom
  change ((Kernel.traj (X := fun _ : ℕ => S) κ 0) ∘ₘ
      initialHistory).map
        observable = _
  rw [Measure.map_comp _ _ hobservable]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [Kernel.map_apply _ hobservable, hpoint]
  simp

/-- The time-zero coordinate of an Ionescu--Tulcea trajectory initialized
from an arbitrary measure has exactly that initial law. -/
theorem homogeneousTrajectoryMeasureFrom_map_zero
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S) :
    (homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → S => path 0) = initial := by
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let trajectory := Kernel.trajMeasure (X := fun _ => S) initial kappa
  have hhist : trajectory.map (Preorder.frestrictLe 0) =
      initial.map (MeasurableEquiv.piUnique _).symm := by
    dsimp [trajectory]
    unfold Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
    congr 1
  let zeroIndex : Finset.Iic 0 := ⟨0, by simp⟩
  let eval0 : ((i : Finset.Iic 0) → S) → S := fun history => history zeroIndex
  have heval0 : Measurable eval0 := measurable_pi_apply zeroIndex
  have hcomp : eval0 ∘ Preorder.frestrictLe 0 =
      (fun path : ℕ → S => path 0) := rfl
  calc
    (homogeneousTrajectoryMeasureFrom K initial).map
          (fun path : ℕ → S => path 0) =
        trajectory.map (eval0 ∘ Preorder.frestrictLe 0) := by
          unfold homogeneousTrajectoryMeasureFrom
          rw [hcomp]
    _ = (trajectory.map (Preorder.frestrictLe 0)).map eval0 := by
      exact (Measure.map_map heval0 (by fun_prop)).symm
    _ = (initial.map (MeasurableEquiv.piUnique _).symm).map eval0 := by
      rw [hhist]
    _ = initial := by
      rw [Measure.map_map heval0 (by fun_prop)]
      convert (Measure.map_id : initial.map id = initial) using 1

/-- The coordinate marginals of the Ionescu--Tulcea trajectory satisfy the
exact homogeneous one-step recursion.  Thus the history-kernel construction
really induces the expected Markov semigroup at candidate indices. -/
theorem homogeneousTrajectoryMeasureFrom_map_succ
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ) :
    (homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → S => path (n + 1)) =
      K ∘ₘ ((homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → S => path n)) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let μ := Kernel.trajMeasure (X := fun _ => S) initial κ
  let last : Finset.Iic n := ⟨n, by simp⟩
  let evalLast : ((i : Finset.Iic n) → S) → S := fun history => history last
  have hevalLast : Measurable evalLast := measurable_pi_apply last
  have hpair :
      μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
        μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hhistory :
      κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) =
        K ∘ₘ (μ.map (fun path => path n)) := by
    calc
      κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) =
          (K ∘ₖ Kernel.deterministic evalLast hevalLast) ∘ₘ
            (μ.map (Preorder.frestrictLe n)) := by
              simp [κ, homogeneousHistoryKernel, evalLast, last,
                Kernel.comp_deterministic_eq_comap]
      _ = K ∘ₘ
          (Kernel.deterministic evalLast hevalLast ∘ₘ
            (μ.map (Preorder.frestrictLe n))) := Measure.comp_assoc.symm
      _ = K ∘ₘ ((μ.map (Preorder.frestrictLe n)).map evalLast) := by
        rw [Measure.deterministic_comp_eq_map]
      _ = K ∘ₘ (μ.map (fun path => path n)) := by
        rw [Measure.map_map hevalLast (by fun_prop)]
        rfl
  symm
  calc
    K ∘ₘ (μ.map (fun path => path n)) =
        κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) := hhistory.symm
    _ = (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n).snd := by
      rw [Measure.snd_compProd]
    _ = (μ.map
          (fun path => (Preorder.frestrictLe n path, path (n + 1)))).snd := by
      rw [hpair]
    _ = μ.map (fun path => path (n + 1)) := by
      exact Measure.snd_map_prodMk (by fun_prop)

/-- Consequently, the `n`th candidate-state marginal is the initial law
acted on by the `n`step transition kernel. -/
theorem homogeneousTrajectoryMeasureFrom_map_eq_pow
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ) :
    (homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → S => path n) =
      (K ^ n) ∘ₘ initial := by
  induction n with
  | zero =>
      rw [homogeneousTrajectoryMeasureFrom_map_zero]
      exact Measure.id_comp.symm
  | succ n ih =>
      rw [homogeneousTrajectoryMeasureFrom_map_succ K initial n, ih,
        Measure.comp_assoc]
      have hpow : K ∘ₖ (K ^ n) = K ^ (n + 1) := by
        change K * K ^ n = K ^ (n + 1)
        exact (pow_succ' K n).symm
      rw [hpow]

/-- On every event determined by the candidate history through index `n`,
the joint next-state law is obtained by integrating the one-step kernel from
the current state.  This is the atomwise form needed for discrete stopping
arguments. -/
theorem homogeneousTrajectoryMeasureFrom_adaptedAtom_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ)
    (A : Set ((i : Finset.Iic n) → S)) (hA : MeasurableSet A)
    (t : Set S) (ht : MeasurableSet t) :
    (homogeneousTrajectoryMeasureFrom K initial)
        ({path : ℕ → S | Preorder.frestrictLe n path ∈ A} ∩
          {path : ℕ → S | path (n + 1) ∈ t}) =
      ∫⁻ path in {path : ℕ → S | Preorder.frestrictLe n path ∈ A},
        K (path n) t ∂homogeneousTrajectoryMeasureFrom K initial := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let μ := Kernel.trajMeasure (X := fun _ => S) initial κ
  let last : Finset.Iic n := ⟨n, by simp⟩
  let evalLast : ((i : Finset.Iic n) → S) → S := fun history => history last
  have hevalLast : Measurable evalLast := measurable_pi_apply last
  have hkernelMeas : Measurable (fun history => K (evalLast history) t) :=
    (Kernel.measurable_coe K ht).comp hevalLast
  have hpair :
      μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
        μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  let Q : Set (((i : Finset.Iic n) → S) × S) := A ×ˢ t
  have hQ : MeasurableSet Q := hA.prod ht
  have hpre :
      (fun path : ℕ → S =>
        (Preorder.frestrictLe n path, path (n + 1))) ⁻¹' Q =
        {path : ℕ → S | Preorder.frestrictLe n path ∈ A} ∩
          {path : ℕ → S | path (n + 1) ∈ t} := by
    ext path
    simp [Q]
  calc
    μ ({path : ℕ → S | Preorder.frestrictLe n path ∈ A} ∩
          {path : ℕ → S | path (n + 1) ∈ t}) =
        (μ.map (fun path =>
          (Preorder.frestrictLe n path, path (n + 1)))) Q := by
            rw [Measure.map_apply (by fun_prop) hQ, hpre]
    _ = (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n) Q := by
      rw [hpair]
    _ = ∫⁻ history in A, κ n history t ∂(μ.map (Preorder.frestrictLe n)) := by
      exact Measure.compProd_apply_prod hA ht
    _ = ∫⁻ history in A, K (evalLast history) t ∂(μ.map (Preorder.frestrictLe n)) := by
      rfl
    _ = ∫⁻ path in {path : ℕ → S | Preorder.frestrictLe n path ∈ A},
          K (path n) t ∂μ := by
      simpa [evalLast, last, Preorder.frestrictLe_apply] using
        (setLIntegral_map (μ := μ) hA hkernelMeas (by fun_prop))

/-- Integral form of the one-step Markov property.  Any bounded measurable
reward of the observed history and next state may be integrated by first
integrating the next state against the transition kernel. -/
theorem integral_homogeneousTrajectoryMeasureFrom_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ)
    (f : (((i : Finset.Iic n) → S) × S) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ pair, ‖f pair‖ ≤ B) :
    ∫ path, f (Preorder.frestrictLe n path, path (n + 1))
        ∂homogeneousTrajectoryMeasureFrom K initial =
      ∫ path,
        (∫ next, f (Preorder.frestrictLe n path, next) ∂K (path n))
        ∂homogeneousTrajectoryMeasureFrom K initial := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let μ := homogeneousTrajectoryMeasureFrom K initial
  let historyLaw := μ.map (Preorder.frestrictLe n)
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure historyLaw :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hpair : historyLaw ⊗ₘ κ n =
      μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    simpa [μ, historyLaw, homogeneousTrajectoryMeasureFrom, κ] using
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => S) (μ₀ := initial)
        (κ := fun k => homogeneousHistoryKernel K k) (a := n))
  have hcompIntegrable : Integrable f (historyLaw ⊗ₘ κ n) := by
    apply Integrable.of_bound hf.aestronglyMeasurable B
    exact ae_of_all _ hB
  have hinner : StronglyMeasurable
      (fun history => ∫ next, f (history, next) ∂(κ n) history) :=
    hf.stronglyMeasurable.integral_kernel_prod_right'
  calc
    (∫ path, f (Preorder.frestrictLe n path, path (n + 1)) ∂μ) =
        ∫ pair, f pair
          ∂(μ.map (fun path =>
            (Preorder.frestrictLe n path, path (n + 1)))) := by
      symm
      exact integral_map (by fun_prop) hf.aestronglyMeasurable
    _ = ∫ pair, f pair ∂(historyLaw ⊗ₘ κ n) := by rw [hpair]
    _ = ∫ history, (∫ next, f (history, next) ∂(κ n) history)
          ∂historyLaw := Measure.integral_compProd hcompIntegrable
    _ = ∫ path,
          (∫ next, f (Preorder.frestrictLe n path, next) ∂K (path n))
          ∂μ := by
      rw [integral_map (by fun_prop) hinner.aestronglyMeasurable]
      rfl

/-- If a stopping-index atom is represented by an event in the history up to
`n`, the same kernel identity holds on that atom.  This is a bounded-index
strong-Markov building block; the remaining real-time theorem must still
derive such representations for arbitrary physical stopping times. -/
theorem homogeneousTrajectoryMeasureFrom_stoppingAtom_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (τ : (ℕ → S) → ℕ) (n : ℕ)
    (A : Set ((i : Finset.Iic n) → S)) (hA : MeasurableSet A)
    (hτ : {path : ℕ → S | τ path = n} =
      {path : ℕ → S | Preorder.frestrictLe n path ∈ A})
    (t : Set S) (ht : MeasurableSet t) :
    (homogeneousTrajectoryMeasureFrom K initial)
        ({path : ℕ → S | τ path = n} ∩
          {path : ℕ → S | path (n + 1) ∈ t}) =
      ∫⁻ path in {path : ℕ → S | τ path = n},
        K (path n) t ∂homogeneousTrajectoryMeasureFrom K initial := by
  rw [hτ]
  exact homogeneousTrajectoryMeasureFrom_adaptedAtom_next
    K initial n A hA t ht

/-- Markov conditional law for a homogeneous trajectory started from an
arbitrary probability distribution. -/
theorem condDistrib_homogeneousTrajectoryMeasureFrom
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ) :
    condDistrib (fun path : ℕ → S => path (n + 1)) (Preorder.frestrictLe n)
        (homogeneousTrajectoryMeasureFrom K initial) =ᵐ[
      (homogeneousTrajectoryMeasureFrom K initial).map (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n := by
  letI (k : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K k) :=
    homogeneousHistoryKernel_isMarkov K k
  unfold homogeneousTrajectoryMeasureFrom
  exact Kernel.condDistrib_trajMeasure

/-- The corresponding conditional law after applying a measurable
observable to the next state. -/
theorem condDistrib_map_homogeneousTrajectoryMeasureFrom
    {U : Type*} [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial]
    (f : S → U) (hf : Measurable f) (n : ℕ) :
    condDistrib (fun path : ℕ → S => f (path (n + 1)))
        (Preorder.frestrictLe n) (homogeneousTrajectoryMeasureFrom K initial) =ᵐ[
      (homogeneousTrajectoryMeasureFrom K initial).map (Preorder.frestrictLe n)]
      (homogeneousHistoryKernel K n).map f := by
  let μ := homogeneousTrajectoryMeasureFrom K initial
  have hcomp := condDistrib_comp (μ := μ) (mβ := MeasurableSpace.pi)
    (Y := fun path : ℕ → S => path (n + 1)) (f := f)
    (Preorder.frestrictLe n : (ℕ → S) → ((i : Finset.Iic n) → S))
    ((measurable_pi_apply (n + 1)).aemeasurable) hf
  have hbase := condDistrib_homogeneousTrajectoryMeasureFrom K initial n
  filter_upwards [hcomp, hbase] with history hcompHistory hbaseHistory
  change condDistrib (fun path : ℕ → S => f (path (n + 1)))
      (Preorder.frestrictLe n) μ history =
    Kernel.map (homogeneousHistoryKernel K n) f history
  rw [show (fun path : ℕ → S => f (path (n + 1))) =
      f ∘ (fun path => path (n + 1)) by rfl]
  rw [hcompHistory, Kernel.map_apply _ hf, Kernel.map_apply _ hf, hbaseHistory]

/-- Any measurable support property of a homogeneous one-step kernel holds
for every adjacent pair when the trajectory starts from an arbitrary
initial measure. -/
theorem ae_homogeneousTrajectoryMeasureFrom_step
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial]
    (R : S → S → Prop)
    (hR : MeasurableSet {pair : S × S | R pair.1 pair.2})
    (hstep : ∀ state, ∀ᵐ next ∂K state, R state next)
    (n : ℕ) :
    ∀ᵐ path ∂homogeneousTrajectoryMeasureFrom K initial,
      R (path n) (path (n + 1)) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let μ := Kernel.trajMeasure (X := fun _ => S) initial κ
  have hpair :
      μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
        μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  let last : ↥(Finset.Iic n) := ⟨n, by simp⟩
  let Q : ((i : Finset.Iic n) → S) × S → Prop :=
    fun pair => R (pair.1 last) pair.2
  let F : (((i : Finset.Iic n) → S) × S) → S × S :=
    fun pair => (pair.1 last, pair.2)
  have hF : Measurable F := by
    exact ((measurable_pi_apply last).comp measurable_fst).prodMk measurable_snd
  have hQ : MeasurableSet {pair | Q pair} := by
    change MeasurableSet (F ⁻¹' {pair : S × S | R pair.1 pair.2})
    exact hR.preimage hF
  have hpairAE : ∀ᵐ pair ∂μ.map
      (fun path => (Preorder.frestrictLe n path, path (n + 1))), Q pair := by
    rw [← hpair]
    apply Measure.ae_compProd_of_ae_ae hQ
    exact Filter.Eventually.of_forall fun history => hstep (history last)
  rw [ae_map_iff (by fun_prop) hQ] at hpairAE
  simpa [Q, F, last, μ, κ, homogeneousTrajectoryMeasureFrom,
    Preorder.frestrictLe_apply] using hpairAE

/-- A timed homogeneous kernel whose every transition increases time yields
a strictly increasing timestamp sequence from any probability initial law. -/
theorem ae_homogeneousTrajectoryMeasureFrom_time_strictMono
    {A : Type*} [MeasurableSpace A]
    (K : Kernel (A × ℝ) (A × ℝ)) [IsMarkovKernel K]
    (initial : Measure (A × ℝ)) [IsProbabilityMeasure initial]
    (hstep : ∀ state, ∀ᵐ next ∂K state, state.2 < next.2) :
    ∀ᵐ path ∂homogeneousTrajectoryMeasureFrom K initial,
      StrictMono (fun n => (path n).2) := by
  have hadj : ∀ n : ℕ,
      ∀ᵐ path ∂homogeneousTrajectoryMeasureFrom K initial,
        (path n).2 < (path (n + 1)).2 := by
    intro n
    exact ae_homogeneousTrajectoryMeasureFrom_step K initial
      (fun state next => state.2 < next.2)
      (measurableSet_lt measurable_fst.snd measurable_snd.snd) hstep n
  filter_upwards [ae_all_iff.2 hadj] with path hpath
  exact strictMono_nat_of_lt_succ hpath

end GenericClock

def timedTrajectoryGap (path : ℕ → TimedAgeState V) (n : ℕ) : ℝ :=
  (path (n + 1)).2 - (path n).2

theorem measurable_timedTrajectoryGap (n : ℕ) :
    Measurable (fun path : ℕ → TimedAgeState V => timedTrajectoryGap path n) := by
  unfold timedTrajectoryGap
  fun_prop

/-- Every complete candidate transition has a rate-`Λ` exponential gap,
independently of its incoming timed state. -/
theorem boundedUniformizedTimedCandidateKernel_gap_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state).map
        (fun next => next.2 - state.2) = expMeasure Λ := by
  let κ := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal state
  have htime := boundedUniformizedTimedCandidateKernel_time_map H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal state
  calc
    κ.map (fun next => next.2 - state.2) =
        (κ.map Prod.snd).map (fun t => t - state.2) := by
      rw [Measure.map_map]
      · rfl
      · fun_prop
      · fun_prop
    _ = ((expMeasure Λ).map (fun gap => state.2 + gap)).map
        (fun t => t - state.2) := by rw [htime]
    _ = (expMeasure Λ).map id := by
      rw [Measure.map_map]
      · congr 1
        funext gap
        simp
      · fun_prop
      · fun_prop
    _ = expMeasure Λ := Measure.map_id

/-- The entire inter-candidate gap sequence of the actual timed trajectory has
the canonical independent product law `⊗ n, Exp(Λ)`. -/
theorem boundedUniformizedTimedCandidateTrajectory_gap_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial).map
        (fun path n => timedTrajectoryGap path n) =
      Measure.infinitePi (fun _ : ℕ => expMeasure Λ) := by
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsProbabilityMeasure (expMeasure Λ) := isProbabilityMeasure_expMeasure hΛ
  change (homogeneousTrajectoryMeasure K (initial, 0)).map
      (fun path n => timedTrajectoryGap path n) = _
  simpa [timedTrajectoryGap, transitionObservable] using
    (homogeneousTrajectoryMeasure_transition_law K (initial, 0)
      (fun state next : TimedAgeState V => next.2 - state.2)
      (by fun_prop) (expMeasure Λ)
      (boundedUniformizedTimedCandidateKernel_gap_map H coefficient hazard M Λ hΛ
        hcoefficient hhazard
        hhazardMeasurable hglobal))

theorem candidateTime_timedTrajectoryGap
    (path : ℕ → TimedAgeState V) (n : ℕ) :
    candidateTime (timedTrajectoryGap path) n = (path n).2 - (path 0).2 := by
  induction n with
  | zero => simp [candidateTime]
  | succ n ih =>
      rw [candidateTime_succ, ih]
      simp only [timedTrajectoryGap]
      ring

theorem measurable_candidateTime_path :
    Measurable (fun gap : ℕ → ℝ => fun n => candidateTime gap n) := by
  apply measurable_pi_iff.2
  intro n
  unfold candidateTime
  fun_prop

/-- The complete timestamp process is distributed as the cumulative sums of
independent rate-`Λ` exponential gaps. -/
theorem boundedUniformizedTimedCandidateTrajectory_time_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial).map
        (fun path n => (path n).2) =
      (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)).map candidateTime := by
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let mu := boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal initial
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K (initial, 0)
  have hzero : ∀ᵐ path ∂mu, (path 0).2 = 0 := by
    have hstate : ∀ᵐ path ∂mu, path 0 = (initial, 0) := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
        (initial, (0 : ℝ)), path 0 = (initial, (0 : ℝ))
      apply (ae_map_iff
        (f := fun path : ℕ → TimedAgeState V => path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initial, (0 : ℝ)))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K (initial, 0)).map
        (fun path => path 0), state = (initial, 0)
      rw [hzeroMap]
      exact (ae_dirac_iff (measurableSet_singleton (initial, 0))).2 rfl
    filter_upwards [hstate] with path hp
    rw [hp]
  have hgap := boundedUniformizedTimedCandidateTrajectory_gap_law H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  calc
    mu.map (fun path n => (path n).2) =
        mu.map (fun path n => candidateTime (timedTrajectoryGap path) n) := by
      apply Measure.map_congr
      filter_upwards [hzero] with path hp
      funext n
      rw [candidateTime_timedTrajectoryGap, hp, sub_zero]
    _ = (mu.map (fun path n => timedTrajectoryGap path n)).map candidateTime := by
      rw [Measure.map_map]
      · rfl
      · exact measurable_candidateTime_path
      · exact measurable_pi_iff.2 fun n => measurable_timedTrajectoryGap n
    _ = (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)).map candidateTime := by
      rw [hgap]

/-- The actual Ionescu--Tulcea timed candidate trajectory is non-explosive:
only finitely many candidate timestamps occur below every finite horizon. -/
theorem ae_boundedUniformizedTimedCandidateTrajectory_nonexplosive
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let mu := boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal initial
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K (initial, 0)
  have hzero : ∀ᵐ path ∂mu, (path 0).2 = 0 := by
    have hstate : ∀ᵐ path ∂mu, path 0 = (initial, 0) := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
        (initial, (0 : ℝ)), path 0 = (initial, (0 : ℝ))
      apply (ae_map_iff
        (f := fun path : ℕ → TimedAgeState V => path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initial, (0 : ℝ)))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K (initial, 0)).map
        (fun path => path 0), state = (initial, 0)
      rw [hzeroMap]
      exact (ae_dirac_iff (measurableSet_singleton (initial, 0))).2 rfl
    filter_upwards [hstate] with path hp
    rw [hp]
  have hgapLaw := boundedUniformizedTimedCandidateTrajectory_gap_law H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedAgeState V => fun n => timedTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n => measurable_timedTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedAgeState V => fun n => timedTrajectoryGap path n)
      mu (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving mu
  have hfinite := hq.ae (ae_exponential_candidates_nonexplosive Λ hΛ)
  filter_upwards [hzero, hfinite] with path hp hpath
  intro T
  have hset : timedCandidateIndicesUpTo path T =
      candidateIndicesUpTo (timedTrajectoryGap path) T := by
    ext n
    simp only [timedCandidateIndicesUpTo, candidateIndicesUpTo, Set.mem_setOf_eq]
    rw [candidateTime_timedTrajectoryGap, hp, sub_zero]
  rw [hset]
  exact hpath T

end Renewal.FinitePDMP
