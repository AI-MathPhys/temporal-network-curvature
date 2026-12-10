import Renewal.StateDependentThinning

/-!
# Independent single-edge thinning kernel

This module constructs the ordinary one-copy accept/reject kernel
independently of the attractive coupling.  It provides the concrete marginal
kernel with which the two coordinate laws of the coupled transition are
identified.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

section GenericMarkKernel

variable {State : Type*} [MeasurableSpace State]

theorem measurable_singleCandidateProbability
    (rate : State → ℝ) (hrate : Measurable rate)
    (Λ : ℝ) (accept : Bool) :
    Measurable (fun state =>
      singleCandidateProbability (rate state) Λ accept) := by
  cases accept with
  | false => exact measurable_const.sub (hrate.div_const Λ)
  | true => exact hrate.div_const Λ

noncomputable def stateDependentSingleCandidatePMF
    (rate : State → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state, 0 ≤ rate state)
    (hBound : ∀ state, rate state ≤ Λ)
    (state : State) : PMF Bool :=
  singleCandidatePMF (rate state) Λ hΛ (hrate state) (hBound state)

omit [MeasurableSpace State] in
@[simp] theorem stateDependentSingleCandidatePMF_apply
    (rate : State → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state, 0 ≤ rate state)
    (hBound : ∀ state, rate state ≤ Λ)
    (state : State) (accept : Bool) :
    stateDependentSingleCandidatePMF rate Λ hΛ hrate hBound state accept =
      ENNReal.ofReal
        (singleCandidateProbability (rate state) Λ accept) := rfl

noncomputable def stateDependentSingleCandidateKernel
    (rate : State → ℝ) (hrateMeasurable : Measurable rate)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state, 0 ≤ rate state)
    (hBound : ∀ state, rate state ≤ Λ) :
    Kernel State Bool where
  toFun state :=
    (stateDependentSingleCandidatePMF rate Λ hΛ hrate hBound state).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro accept haccept
    by_cases ha : accept ∈ s
    · simp only [Set.indicator_of_mem ha,
        stateDependentSingleCandidatePMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_singleCandidateProbability rate hrateMeasurable Λ accept)
    · simp [Set.indicator_of_notMem ha]

theorem stateDependentSingleCandidateKernel_isMarkov
    (rate : State → ℝ) (hrateMeasurable : Measurable rate)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state, 0 ≤ rate state)
    (hBound : ∀ state, rate state ≤ Λ) :
    IsMarkovKernel
      (stateDependentSingleCandidateKernel rate hrateMeasurable Λ hΛ
        hrate hBound) := by
  constructor
  intro state
  change IsProbabilityMeasure
    ((stateDependentSingleCandidatePMF rate Λ hΛ hrate hBound
      state).toMeasure)
  infer_instance

end GenericMarkKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem measurable_applySingleCandidateMark (edge : Hyperedge V) :
    Measurable (fun input : (V → ℝ) × Bool =>
      applySingleCandidateMark edge input.1 input.2) := by
  have haccept : MeasurableSet
      {input : (V → ℝ) × Bool | input.2 = true} :=
    measurableSet_eq_fun measurable_snd measurable_const
  rw [show (fun input : (V → ℝ) × Bool =>
      applySingleCandidateMark edge input.1 input.2) =
      fun input => if input.2 = true then resetEdge edge input.1
        else input.1 by
    funext input
    cases input.2 <;> simp [applySingleCandidateMark]]
  exact Measurable.piecewise haccept
    ((measurable_resetEdge edge).comp measurable_fst) measurable_fst

/-- Independently constructed accept/reject mark kernel for one edge. -/
noncomputable def singleEdgeCandidateKernel
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    Kernel (V → ℝ) Bool :=
  stateDependentSingleCandidateKernel
    (fun age => edgeIntensity coefficient hazard age edge)
    (measurable_edgeIntensity coefficient hazard hhazardMeasurable edge)
    Λ hΛ
    (fun age =>
      edgeIntensity_nonneg coefficient hazard hcoefficient hhazard age edge)
    hBound

omit [DecidableEq V] in
theorem singleEdgeCandidateKernel_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    IsMarkovKernel
      (singleEdgeCandidateKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound) :=
  stateDependentSingleCandidateKernel_isMarkov _ _ Λ hΛ _ hBound

/-- Single-copy post-reset transition at one fixed candidate clock. -/
noncomputable def singleEdgeResetKernel
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    Kernel (V → ℝ) (V → ℝ) := by
  let markKernel :=
    singleEdgeCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    singleEdgeCandidateKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (V → ℝ) (V → ℝ))
      (Kernel.prodMkLeft (V → ℝ) markKernel))
    (fun input => applySingleCandidateMark edge input.1 input.2)

theorem singleEdgeResetKernel_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ) :
    IsMarkovKernel
      (singleEdgeResetKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound) := by
  let markKernel :=
    singleEdgeCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    singleEdgeCandidateKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (V → ℝ) (V → ℝ))
        (Kernel.prodMkLeft (V → ℝ) markKernel))
      (fun input => applySingleCandidateMark edge input.1 input.2))
  exact Kernel.IsMarkovKernel.map _
    (measurable_applySingleCandidateMark edge)

theorem singleEdgeResetKernel_apply
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ)
    (age : V → ℝ) :
    singleEdgeResetKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound age =
      (singleCandidateNextPMF edge age
        (edgeIntensity coefficient hazard age edge) Λ hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          age edge)
        (hBound age)).toMeasure := by
  let markKernel :=
    singleEdgeCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    singleEdgeCandidateKernel_isMarkov coefficient hazard hcoefficient hhazard
      hhazardMeasurable edge Λ hΛ hBound
  unfold singleEdgeResetKernel
  rw [Kernel.map_apply _ (measurable_applySingleCandidateMark edge)]
  ext s hs
  let output : Bool → V → ℝ :=
    fun accept => applySingleCandidateMark edge age accept
  have houtput : Measurable output :=
    (measurable_applySingleCandidateMark edge).comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply
    (measurable_applySingleCandidateMark edge) hs]
  have hpre : MeasurableSet
      ((fun input : (V → ℝ) × Bool =>
        applySingleCandidateMark edge input.1 input.2) ⁻¹' s) :=
    hs.preimage (measurable_applySingleCandidateMark edge)
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  · change
      (stateDependentSingleCandidatePMF
        (fun age => edgeIntensity coefficient hazard age edge) Λ hΛ _ _
        age).toMeasure (output ⁻¹' s) =
        (singleCandidateNextPMF edge age
          (edgeIntensity coefficient hazard age edge) Λ hΛ _ _).toMeasure s
    let p := stateDependentSingleCandidatePMF
      (fun age => edgeIntensity coefficient hazard age edge) Λ hΛ
      (fun current =>
        edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          current edge)
      hBound age
    calc
      p.toMeasure (output ⁻¹' s) =
          (Measure.map output p.toMeasure) s :=
        (Measure.map_apply houtput hs).symm
      _ = (p.map output).toMeasure s := by
        rw [PMF.toMeasure_map output p houtput]
      _ = _ := by rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (V → ℝ) markKernel) hpre age

/-- Exact lower-coordinate marginal identification of the attractive reset
transition with the independently constructed one-copy edge kernel. -/
theorem edgeAttractiveTransitionKernel_map_lower_eq_single
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ)
    (state : OrderedPairState V) :
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ (fun pair => hBound pair.1.1)
        state).map (fun next => next.1.1) =
      singleEdgeResetKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound state.1.1 := by
  rw [edgeAttractiveTransitionKernel_map_lower,
    singleEdgeResetKernel_apply]

/-- Exact upper-coordinate marginal identification. -/
theorem edgeAttractiveTransitionKernel_map_upper_eq_single
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ age : V → ℝ,
      edgeIntensity coefficient hazard age edge ≤ Λ)
    (state : OrderedPairState V) :
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ (fun pair => hBound pair.1.1)
        state).map (fun next => next.1.2) =
      singleEdgeResetKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable edge Λ hΛ hBound state.1.2 := by
  rw [edgeAttractiveTransitionKernel_map_upper,
    singleEdgeResetKernel_apply]

end

end Renewal.FinitePDMP
