import Renewal.SingleEdgeThinning
import Renewal.AttractiveTimedCandidate

/-!
# Timed marginal identification for the attractive candidate

This file constructs the independent single-copy exponential-flow/reset
kernel and proves that both coordinate pushforwards of the complete timed
attractive candidate kernel equal that one-copy kernel.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total single-copy aging map matching the coupled flow's nonnegative
clamp. -/
def clampedAgeFlow (input : (V → ℝ) × ℝ) : V → ℝ :=
  ageFlow input.1 (max input.2 0)

omit [DecidableEq V] in
theorem measurable_clampedAgeFlow :
    Measurable (clampedAgeFlow : ((V → ℝ) × ℝ) → V → ℝ) :=
  measurable_ageFlow.comp
    (measurable_fst.prodMk (measurable_snd.max measurable_const))

/-- Independent single-copy exponential aging kernel. -/
noncomputable def clampedExponentialAgeFlowKernel
    (Λ : ℝ) : Kernel (V → ℝ) (V → ℝ) := by
  let waitKernel : Kernel (V → ℝ) ℝ :=
    Kernel.const (V → ℝ) (expMeasure Λ)
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (V → ℝ) (V → ℝ))
      (Kernel.prodMkLeft (V → ℝ) waitKernel))
    clampedAgeFlow

omit [DecidableEq V] in
theorem clampedExponentialAgeFlowKernel_isMarkov
    (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (clampedExponentialAgeFlowKernel (V := V) Λ) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let waitKernel : Kernel (V → ℝ) ℝ :=
    Kernel.const (V → ℝ) (expMeasure Λ)
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (V → ℝ) (V → ℝ))
        (Kernel.prodMkLeft (V → ℝ) waitKernel))
      clampedAgeFlow)
  exact Kernel.IsMarkovKernel.map _ measurable_clampedAgeFlow

omit [DecidableEq V] in
theorem clampedExponentialAgeFlowKernel_apply
    (Λ : ℝ) (hΛ : 0 < Λ) (age : V → ℝ) :
    clampedExponentialAgeFlowKernel (V := V) Λ age =
      (expMeasure Λ).map (fun gap => ageFlow age (max gap 0)) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  unfold clampedExponentialAgeFlowKernel
  rw [Kernel.map_apply _ measurable_clampedAgeFlow]
  ext s hs
  let output : ℝ → V → ℝ := fun gap => ageFlow age (max gap 0)
  have houtput : Measurable output :=
    measurable_ageFlow.comp
      (measurable_const.prodMk (measurable_id.max measurable_const))
  rw [Measure.map_apply measurable_clampedAgeFlow hs]
  have hpre : MeasurableSet (clampedAgeFlow ⁻¹' s) :=
    hs.preimage measurable_clampedAgeFlow
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (V → ℝ)
        (Kernel.const (V → ℝ) (expMeasure Λ))) hpre age

omit [DecidableEq V] in
theorem attractiveExponentialFlowKernel_apply
    (Λ : ℝ) (hΛ : 0 < Λ) (state : OrderedPairState V) :
    attractiveExponentialFlowKernel Λ state =
      (expMeasure Λ).map (fun gap => orderedPairFlow (state, gap)) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  unfold attractiveExponentialFlowKernel
  rw [Kernel.map_apply _ measurable_orderedPairFlow]
  ext s hs
  let output : ℝ → OrderedPairState V :=
    fun gap => orderedPairFlow (state, gap)
  have houtput : Measurable output :=
    measurable_orderedPairFlow.comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_orderedPairFlow hs]
  have hpre : MeasurableSet (orderedPairFlow ⁻¹' s) :=
    hs.preimage measurable_orderedPairFlow
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (OrderedPairState V)
        (Kernel.const (OrderedPairState V) (expMeasure Λ))) hpre state

omit [DecidableEq V] in
theorem attractiveExponentialFlowKernel_map_lower
    (Λ : ℝ) (hΛ : 0 < Λ) (state : OrderedPairState V) :
    (attractiveExponentialFlowKernel Λ state).map
        (fun next => next.1.1) =
      clampedExponentialAgeFlowKernel Λ state.1.1 := by
  rw [attractiveExponentialFlowKernel_apply Λ hΛ,
    clampedExponentialAgeFlowKernel_apply Λ hΛ]
  let output : ℝ → OrderedPairState V :=
    fun gap => orderedPairFlow (state, gap)
  have houtput : Measurable output :=
    measurable_orderedPairFlow.comp
      (measurable_const.prodMk measurable_id)
  calc
    Measure.map (fun next : OrderedPairState V => next.1.1)
        (Measure.map output (expMeasure Λ)) =
      Measure.map ((fun next : OrderedPairState V => next.1.1) ∘ output)
        (expMeasure Λ) :=
      Measure.map_map (measurable_fst.comp measurable_subtype_coe) houtput
    _ = _ := by rfl

omit [DecidableEq V] in
theorem attractiveExponentialFlowKernel_map_upper
    (Λ : ℝ) (hΛ : 0 < Λ) (state : OrderedPairState V) :
    (attractiveExponentialFlowKernel Λ state).map
        (fun next => next.1.2) =
      clampedExponentialAgeFlowKernel Λ state.1.2 := by
  rw [attractiveExponentialFlowKernel_apply Λ hΛ,
    clampedExponentialAgeFlowKernel_apply Λ hΛ]
  let output : ℝ → OrderedPairState V :=
    fun gap => orderedPairFlow (state, gap)
  have houtput : Measurable output :=
    measurable_orderedPairFlow.comp
      (measurable_const.prodMk measurable_id)
  calc
    Measure.map (fun next : OrderedPairState V => next.1.2)
        (Measure.map output (expMeasure Λ)) =
      Measure.map ((fun next : OrderedPairState V => next.1.2) ∘ output)
        (expMeasure Λ) :=
      Measure.map_map (measurable_snd.comp measurable_subtype_coe) houtput
    _ = _ := by rfl

/-- Independent single-copy timed edge-candidate kernel. -/
noncomputable def singleTimedEdgeCandidateKernel
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    Kernel (V → ℝ) (V → ℝ) :=
  Kernel.comp
    (singleEdgeResetKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound)
    (clampedExponentialAgeFlowKernel Λ)

theorem singleTimedEdgeCandidateKernel_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    IsMarkovKernel
      (singleTimedEdgeCandidateKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable edge Λ hΛ hBound) := by
  letI : IsMarkovKernel (clampedExponentialAgeFlowKernel
      (V := V) Λ) :=
    clampedExponentialAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (singleEdgeResetKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound) :=
    singleEdgeResetKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  unfold singleTimedEdgeCandidateKernel
  exact Kernel.IsMarkovKernel.comp _ _

/-- Generic intertwining lemma used to pass a one-step coordinate identity
through the preceding flow kernel. -/
theorem map_bind_eq_bind_map_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (hmap : ∀ x, (K x).map f = L (f x)) :
    (μ.bind K).map f = (μ.map f).bind L := by
  ext s hs
  rw [Measure.map_apply hf hs,
    Measure.bind_apply (hs.preimage hf) (Kernel.aemeasurable K),
    Measure.bind_apply hs (Kernel.aemeasurable L),
    lintegral_map (Kernel.measurable_coe L hs) hf]
  apply lintegral_congr
  intro x
  have heval := congrArg (fun measure : Measure Y => measure s) (hmap x)
  change (Measure.map f (K x)) s = (L (f x)) s at heval
  rw [Measure.map_apply hf hs] at heval
  exact heval

theorem timedEdgeAttractiveCandidateKernel_map_lower
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ)
    (state : OrderedPairState V) :
    (timedEdgeAttractiveCandidateKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ
          (fun pair => hBound pair.1.1) state).map
        (fun next => next.1.1) =
      singleTimedEdgeCandidateKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound state.1.1 := by
  let coupledReset :=
    edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ (fun pair => hBound pair.1.1)
  let singleReset :=
    singleEdgeResetKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  let coupledFlow := attractiveExponentialFlowKernel (V := V) Λ
  let singleFlow := clampedExponentialAgeFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    edgeAttractiveTransitionKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ _
  letI : IsMarkovKernel singleReset :=
    singleEdgeResetKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  letI : IsMarkovKernel coupledFlow :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map
      (fun next => next.1.1) =
    (singleFlow state.1.1).bind singleReset
  calc
    _ = ((coupledFlow state).map (fun next => next.1.1)).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset (fun next => next.1.1)
        (measurable_fst.comp measurable_subtype_coe)
        (edgeAttractiveTransitionKernel_map_lower_eq_single coefficient
          hazard hcoefficient hhazard hhazardMeasurable hanti edge Λ hΛ
          hBound)
    _ = _ := by rw [attractiveExponentialFlowKernel_map_lower Λ hΛ]

theorem timedEdgeAttractiveCandidateKernel_map_upper
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ)
    (state : OrderedPairState V) :
    (timedEdgeAttractiveCandidateKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ
          (fun pair => hBound pair.1.1) state).map
        (fun next => next.1.2) =
      singleTimedEdgeCandidateKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound state.1.2 := by
  let coupledReset :=
    edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ (fun pair => hBound pair.1.1)
  let singleReset :=
    singleEdgeResetKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  let coupledFlow := attractiveExponentialFlowKernel (V := V) Λ
  let singleFlow := clampedExponentialAgeFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    edgeAttractiveTransitionKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ _
  letI : IsMarkovKernel singleReset :=
    singleEdgeResetKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  letI : IsMarkovKernel coupledFlow :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map
      (fun next => next.1.2) =
    (singleFlow state.1.2).bind singleReset
  calc
    _ = ((coupledFlow state).map (fun next => next.1.2)).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset (fun next => next.1.2)
        (measurable_snd.comp measurable_subtype_coe)
        (edgeAttractiveTransitionKernel_map_upper_eq_single coefficient
          hazard hcoefficient hhazard hhazardMeasurable hanti edge Λ hΛ
          hBound)
    _ = _ := by rw [attractiveExponentialFlowKernel_map_upper Λ hΛ]

/-! ## Candidate-trajectory marginal identification -/

noncomputable def singleTimedEdgeKernelSequence
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ) :
    ℕ → Kernel (V → ℝ) (V → ℝ) :=
  fun n =>
    singleTimedEdgeCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable (edge n) Λ hΛ (hBound n)

theorem singleTimedEdgeKernelSequence_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ) :
    ∀ n, IsMarkovKernel
      (singleTimedEdgeKernelSequence coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound n) := by
  intro n
  exact singleTimedEdgeCandidateKernel_isMarkov coefficient hazard
    hcoefficient hhazard hhazardMeasurable (edge n) Λ hΛ (hBound n)

noncomputable def singleTimedEdgeTrajectoryMeasure
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ)
    (initial : V → ℝ) :
    Measure (ℕ → V → ℝ) :=
  inhomogeneousTrajectoryMeasure
    (singleTimedEdgeKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound)
    (singleTimedEdgeKernelSequence_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable edge Λ hΛ hBound)
    initial

theorem singleTimedEdgeTrajectoryMeasure_isProbability
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (singleTimedEdgeTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable edge Λ hΛ hBound initial) :=
  inhomogeneousTrajectoryMeasure_isProbability _ _ initial

/-- At every candidate index, the lower-coordinate marginal of the complete
timed attractive trajectory is exactly the independently constructed
single-copy trajectory marginal. -/
theorem timedEdgeAttractiveTrajectory_map_lower_at
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((timedEdgeAttractiveTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ
          (fun k pair => hBound k pair.1.1) initial).map
        (fun path => path n)).map (fun state => state.1.1) =
      (singleTimedEdgeTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable edge Λ hΛ hBound initial.1.1).map
        (fun path => path n) := by
  let coupledK :=
    timedEdgeAttractiveKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ
        (fun k pair => hBound k pair.1.1)
  let coupledHK : ∀ k, IsMarkovKernel (coupledK k) :=
    timedEdgeAttractiveKernelSequence_isMarkov coefficient hazard
      hcoefficient hhazard hhazardMeasurable hanti edge Λ hΛ _
  let singleK :=
    singleTimedEdgeKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  let singleHK : ∀ k, IsMarkovKernel (singleK k) :=
    singleTimedEdgeKernelSequence_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable edge Λ hΛ hBound
  let coupledμ := inhomogeneousTrajectoryMeasure coupledK coupledHK initial
  let singleμ :=
    inhomogeneousTrajectoryMeasure singleK singleHK initial.1.1
  letI : IsProbabilityMeasure coupledμ :=
    inhomogeneousTrajectoryMeasure_isProbability coupledK coupledHK initial
  letI : IsProbabilityMeasure singleμ :=
    inhomogeneousTrajectoryMeasure_isProbability singleK singleHK initial.1.1
  change ((coupledμ.map (fun path => path n)).map
      (fun state => state.1.1)) =
    singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [inhomogeneousTrajectoryMeasure_map_zero,
        inhomogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac'
        (show Measurable
          (fun state : OrderedPairState V => state.1.1) from
            measurable_fst.comp measurable_subtype_coe)]
  | succ n ih =>
      rw [inhomogeneousTrajectoryMeasure_map_succ,
        inhomogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind
        (coupledK n)).map (fun state => state.1.1)) =
          (singleμ.map (fun path => path n)).bind (singleK n)
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            (fun state => state.1.1)).bind (singleK n) :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) (coupledK n) (singleK n)
            (fun state => state.1.1)
            (measurable_fst.comp measurable_subtype_coe)
            (timedEdgeAttractiveCandidateKernel_map_lower coefficient hazard
              hcoefficient hhazard hhazardMeasurable hanti (edge n) Λ hΛ
              (hBound n))
        _ = _ := by rw [ih]

/-- The analogous exact upper-coordinate trajectory marginal. -/
theorem timedEdgeAttractiveTrajectory_map_upper_at
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (age : V → ℝ),
      edgeIntensity coefficient hazard age (edge n) ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((timedEdgeAttractiveTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ
          (fun k pair => hBound k pair.1.1) initial).map
        (fun path => path n)).map (fun state => state.1.2) =
      (singleTimedEdgeTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable edge Λ hΛ hBound initial.1.2).map
        (fun path => path n) := by
  let coupledK :=
    timedEdgeAttractiveKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ
        (fun k pair => hBound k pair.1.1)
  let coupledHK : ∀ k, IsMarkovKernel (coupledK k) :=
    timedEdgeAttractiveKernelSequence_isMarkov coefficient hazard
      hcoefficient hhazard hhazardMeasurable hanti edge Λ hΛ _
  let singleK :=
    singleTimedEdgeKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  let singleHK : ∀ k, IsMarkovKernel (singleK k) :=
    singleTimedEdgeKernelSequence_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable edge Λ hΛ hBound
  let coupledμ := inhomogeneousTrajectoryMeasure coupledK coupledHK initial
  let singleμ :=
    inhomogeneousTrajectoryMeasure singleK singleHK initial.1.2
  letI : IsProbabilityMeasure coupledμ :=
    inhomogeneousTrajectoryMeasure_isProbability coupledK coupledHK initial
  letI : IsProbabilityMeasure singleμ :=
    inhomogeneousTrajectoryMeasure_isProbability singleK singleHK initial.1.2
  change ((coupledμ.map (fun path => path n)).map
      (fun state => state.1.2)) =
    singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [inhomogeneousTrajectoryMeasure_map_zero,
        inhomogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac'
        (show Measurable
          (fun state : OrderedPairState V => state.1.2) from
            measurable_snd.comp measurable_subtype_coe)]
  | succ n ih =>
      rw [inhomogeneousTrajectoryMeasure_map_succ,
        inhomogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind
        (coupledK n)).map (fun state => state.1.2)) =
          (singleμ.map (fun path => path n)).bind (singleK n)
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            (fun state => state.1.2)).bind (singleK n) :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) (coupledK n) (singleK n)
            (fun state => state.1.2)
            (measurable_snd.comp measurable_subtype_coe)
            (timedEdgeAttractiveCandidateKernel_map_upper coefficient hazard
              hcoefficient hhazard hhazardMeasurable hanti (edge n) Λ hΛ
              (hBound n))
        _ = _ := by rw [ih]

end

end Renewal.FinitePDMP
