import Renewal.StateDependentThinning

/-!
# Iterated state-dependent attractive candidates

This file packages the one-candidate thinning transition as an
Ionescu--Tulcea trajectory law.  The edge may vary with the candidate index,
and every trajectory value remains an ordered nonnegative pair by its state
type.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

section Inhomogeneous

variable {S : Type*} [MeasurableSpace S]

/-- Turn an inhomogeneous sequence of state kernels into the
history-dependent kernels expected by `Kernel.trajMeasure`. -/
noncomputable def inhomogeneousHistoryKernel
    (K : ℕ → Kernel S S) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → S) S :=
  homogeneousHistoryKernel (K n) n

theorem inhomogeneousHistoryKernel_isMarkov
    (K : ℕ → Kernel S S) (hK : ∀ n, IsMarkovKernel (K n)) (n : ℕ) :
    IsMarkovKernel (inhomogeneousHistoryKernel K n) := by
  letI : IsMarkovKernel (K n) := hK n
  exact homogeneousHistoryKernel_isMarkov (K n) n

/-- Ionescu--Tulcea law of an inhomogeneous discrete candidate chain. -/
noncomputable def inhomogeneousTrajectoryMeasure
    (K : ℕ → Kernel S S) (hK : ∀ n, IsMarkovKernel (K n))
    (initial : S) :
    Measure (ℕ → S) := by
  letI (n : ℕ) : IsMarkovKernel (inhomogeneousHistoryKernel K n) :=
    inhomogeneousHistoryKernel_isMarkov K hK n
  exact Kernel.trajMeasure (X := fun _ => S) (Measure.dirac initial)
    (inhomogeneousHistoryKernel K)

theorem inhomogeneousTrajectoryMeasure_isProbability
    (K : ℕ → Kernel S S) (hK : ∀ n, IsMarkovKernel (K n))
    (initial : S) :
    IsProbabilityMeasure (inhomogeneousTrajectoryMeasure K hK initial) := by
  letI (n : ℕ) : IsMarkovKernel (inhomogeneousHistoryKernel K n) :=
    inhomogeneousHistoryKernel_isMarkov K hK n
  unfold inhomogeneousTrajectoryMeasure
  infer_instance

theorem inhomogeneousTrajectoryMeasure_map_zero
    (K : ℕ → Kernel S S) (hK : ∀ n, IsMarkovKernel (K n))
    (initial : S) :
    (inhomogeneousTrajectoryMeasure K hK initial).map
        (fun path : ℕ → S => path 0) =
      Measure.dirac initial := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    inhomogeneousHistoryKernel K
  letI (k : ℕ) : IsMarkovKernel (κ k) :=
    inhomogeneousHistoryKernel_isMarkov K hK k
  let μ := Kernel.trajMeasure (X := fun _ => S)
    (Measure.dirac initial) κ
  let zeroIndex : Finset.Iic 0 := ⟨0, by simp⟩
  let eval0 : ((i : Finset.Iic 0) → S) → S :=
    fun history => history zeroIndex
  have heval0 : Measurable eval0 := measurable_pi_apply zeroIndex
  have hhist : μ.map (Preorder.frestrictLe 0) =
      (Measure.dirac initial).map (MeasurableEquiv.piUnique _).symm := by
    dsimp [μ]
    unfold Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
    congr 1
  change μ.map (fun path : ℕ → S => path 0) = Measure.dirac initial
  calc
    _ = μ.map (eval0 ∘ Preorder.frestrictLe 0) := by rfl
    _ = (μ.map (Preorder.frestrictLe 0)).map eval0 :=
      (Measure.map_map heval0 (by fun_prop)).symm
    _ = ((Measure.dirac initial).map
        (MeasurableEquiv.piUnique _).symm).map eval0 := by rw [hhist]
    _ = Measure.dirac initial := by
      rw [Measure.map_map heval0 (by fun_prop)]
      convert (Measure.map_id : (Measure.dirac initial).map id =
        Measure.dirac initial) using 1

/-- Exact one-step recursion for the coordinate marginals of an
inhomogeneous Ionescu--Tulcea trajectory. -/
theorem inhomogeneousTrajectoryMeasure_map_succ
    (K : ℕ → Kernel S S) (hK : ∀ n, IsMarkovKernel (K n))
    (initial : S) (n : ℕ) :
    (inhomogeneousTrajectoryMeasure K hK initial).map
        (fun path : ℕ → S => path (n + 1)) =
      K n ∘ₘ ((inhomogeneousTrajectoryMeasure K hK initial).map
        (fun path : ℕ → S => path n)) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    inhomogeneousHistoryKernel K
  letI (k : ℕ) : IsMarkovKernel (κ k) :=
    inhomogeneousHistoryKernel_isMarkov K hK k
  let μ := Kernel.trajMeasure (X := fun _ => S)
    (Measure.dirac initial) κ
  let last : Finset.Iic n := ⟨n, by simp⟩
  let evalLast : ((i : Finset.Iic n) → S) → S :=
    fun history => history last
  have hevalLast : Measurable evalLast := measurable_pi_apply last
  have hpair :
      μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
        μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hhistory :
      κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) =
        K n ∘ₘ (μ.map (fun path => path n)) := by
    calc
      κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) =
          (K n ∘ₖ Kernel.deterministic evalLast hevalLast) ∘ₘ
            (μ.map (Preorder.frestrictLe n)) := by
              simp [κ, inhomogeneousHistoryKernel,
                homogeneousHistoryKernel, evalLast, last,
                Kernel.comp_deterministic_eq_comap]
      _ = K n ∘ₘ
          (Kernel.deterministic evalLast hevalLast ∘ₘ
            (μ.map (Preorder.frestrictLe n))) := Measure.comp_assoc.symm
      _ = K n ∘ₘ ((μ.map (Preorder.frestrictLe n)).map evalLast) := by
        rw [Measure.deterministic_comp_eq_map]
      _ = K n ∘ₘ (μ.map (fun path => path n)) := by
        rw [Measure.map_map hevalLast (by fun_prop)]
        rfl
  change μ.map (fun path => path (n + 1)) =
    K n ∘ₘ (μ.map (fun path => path n))
  symm
  calc
    K n ∘ₘ (μ.map (fun path => path n)) =
        κ n ∘ₘ (μ.map (Preorder.frestrictLe n)) := hhistory.symm
    _ = (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n).snd := by
      rw [Measure.snd_compProd]
    _ = (μ.map
          (fun path => (Preorder.frestrictLe n path, path (n + 1)))).snd := by
      rw [hpair]
    _ = μ.map (fun path => path (n + 1)) :=
      Measure.snd_map_prodMk (by fun_prop)

end Inhomogeneous

section AttractiveModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state-dependent attractive transition used at candidate index `n`. -/
noncomputable def edgeAttractiveKernelSequence
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ) :
    ℕ → Kernel (OrderedPairState V) (OrderedPairState V) :=
  fun n =>
    edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti (edge n) Λ hΛ (hBound n)

theorem edgeAttractiveKernelSequence_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ) :
    ∀ n, IsMarkovKernel
      (edgeAttractiveKernelSequence coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound n) := by
  intro n
  exact edgeAttractiveTransitionKernel_isMarkov coefficient hazard
    hcoefficient hhazard hhazardMeasurable hanti (edge n) Λ hΛ (hBound n)

/-- The full discrete candidate trajectory of the state-dependent attractive
coupling. -/
noncomputable def edgeAttractiveTrajectoryMeasure
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ)
    (initial : OrderedPairState V) :
    Measure (ℕ → OrderedPairState V) :=
  inhomogeneousTrajectoryMeasure
    (edgeAttractiveKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound)
    (edgeAttractiveKernelSequence_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ hBound)
    initial

theorem edgeAttractiveTrajectoryMeasure_isProbability
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ)
    (initial : OrderedPairState V) :
    IsProbabilityMeasure
      (edgeAttractiveTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound initial) :=
  inhomogeneousTrajectoryMeasure_isProbability _ _ initial

omit [Fintype V] [DecidableEq V] in
/-- Pathwise attractiveness is now structural: every coordinate of the
constructed trajectory is an ordered nonnegative pair. -/
theorem edgeAttractiveTrajectory_ordered
    (path : ℕ → OrderedPairState V) (n : ℕ) :
    OrderedNonnegativePair (path n).1 :=
  (path n).property

end AttractiveModel

end

end Renewal.FinitePDMP
