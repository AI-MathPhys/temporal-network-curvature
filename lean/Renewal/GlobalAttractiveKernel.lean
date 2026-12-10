import Renewal.GlobalAttractiveThinning

/-!
# State-dependent all-edge attractive kernel

This module upgrades the finite all-edge common/excess PMF to a measurable
Markov kernel on ordered age pairs.  The sampled operation preserves the
coordinatewise order pathwise.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem measurable_globalAttractiveMarkProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (Λ : ℝ) (mark : GlobalAttractiveMark H) :
    Measurable (fun state : OrderedPairState V =>
      globalAttractiveMarkProbability H coefficient hazard
        state.1.1 state.1.2 Λ mark) := by
  cases mark with
  | none =>
      exact measurable_const.sub
        (((measurable_totalIntensity H coefficient hazard hhazardMeasurable).comp
          (measurable_fst.comp measurable_subtype_coe)).div_const Λ)
  | some pair =>
      rcases pair with ⟨edge, mode⟩
      cases mode with
      | false =>
          exact
            ((measurable_edgeIntensity coefficient hazard hhazardMeasurable
              edge).comp
                (measurable_snd.comp measurable_subtype_coe)).div_const Λ
      | true =>
          exact
            (((measurable_edgeIntensity coefficient hazard hhazardMeasurable
              edge).comp
                (measurable_fst.comp measurable_subtype_coe)).sub
              ((measurable_edgeIntensity coefficient hazard hhazardMeasurable
                edge).comp
                  (measurable_snd.comp measurable_subtype_coe))).div_const Λ

/-- The bounded state-dependent all-edge attractive mark PMF. -/
noncomputable def boundedGlobalAttractiveMarkPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    PMF (GlobalAttractiveMark H) :=
  globalAttractiveMarkPMF H coefficient hazard hcoefficient
    (fun u a => (hhazard u a).1) hanti state.1.1 state.1.2 state.property.2
    Λ hΛ
    ((totalIntensity_le_bound H coefficient hazard M hcoefficient hhazard
      state.1.1).trans hglobal)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem boundedGlobalAttractiveMarkPMF_apply
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) (mark : GlobalAttractiveMark H) :
    boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hanti hglobal state mark =
      ENNReal.ofReal
        (globalAttractiveMarkProbability H coefficient hazard
          state.1.1 state.1.2 Λ mark) := rfl

/-- The common/excess/idle all-edge law as a measurable state-dependent
kernel. -/
noncomputable def boundedGlobalAttractiveMarkKernel
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (OrderedPairState V) (GlobalAttractiveMark H) where
  toFun state :=
    (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro mark hmark
    by_cases hm : mark ∈ s
    · simp only [Set.indicator_of_mem hm,
        boundedGlobalAttractiveMarkPMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_globalAttractiveMarkProbability H coefficient hazard
          hhazardMeasurable Λ mark)
    · simp [Set.indicator_of_notMem hm]

omit [DecidableEq V] in
theorem boundedGlobalAttractiveMarkKernel_isMarkov
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedGlobalAttractiveMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  constructor
  intro state
  change IsProbabilityMeasure
    ((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state).toMeasure)
  infer_instance

/-- Graphical operation encoded by an all-edge mark. -/
def GlobalAttractiveMark.operation
    {H : Hypergraph V} : GlobalAttractiveMark H → AttractiveOperation V
  | none => .flow 0
  | some (edge, false) => .commonReset edge
  | some (edge, true) => .lowerReset edge

omit [Fintype V] [DecidableEq V] in
@[simp] theorem globalAttractiveMark_operation_valid
    {H : Hypergraph V} (mark : GlobalAttractiveMark H) :
    mark.operation.Valid := by
  cases mark with
  | none => simp [GlobalAttractiveMark.operation, AttractiveOperation.Valid]
  | some pair =>
      rcases pair with ⟨edge, mode⟩
      cases mode <;>
        simp [GlobalAttractiveMark.operation, AttractiveOperation.Valid]

/-- Apply a sampled all-edge mark while retaining the ordered-state proof. -/
def applyOrderedGlobalAttractiveMark
    {H : Hypergraph V}
    (input : OrderedPairState V × GlobalAttractiveMark H) :
    OrderedPairState V :=
  ⟨applyAttractiveOperation input.2.operation input.1.1,
    applyAttractiveOperation_preserves_order input.2.operation input.1.1
      (globalAttractiveMark_operation_valid input.2) input.1.property⟩

omit [Fintype V] in
theorem applyOrderedGlobalAttractiveMark_val
    {H : Hypergraph V}
    (input : OrderedPairState V × GlobalAttractiveMark H) :
    (applyOrderedGlobalAttractiveMark input).1 =
      (applyMark input.2.lowerProjection input.1.1.1,
        applyMark input.2.upperProjection input.1.1.2) := by
  rcases input with ⟨state, mark⟩
  cases mark with
  | none =>
      simp [applyOrderedGlobalAttractiveMark,
        GlobalAttractiveMark.operation, applyAttractiveOperation,
        GlobalAttractiveMark.lowerProjection,
        GlobalAttractiveMark.upperProjection, applyMark]
  | some pair =>
      rcases pair with ⟨edge, mode⟩
      cases mode <;>
        rfl

theorem measurable_applyOrderedGlobalAttractiveMark
    {H : Hypergraph V} [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    Measurable (applyOrderedGlobalAttractiveMark :
      OrderedPairState V × GlobalAttractiveMark H → OrderedPairState V) := by
  apply Measurable.subtype_mk
  change Measurable (fun input : OrderedPairState V × GlobalAttractiveMark H =>
    applyAttractiveOperation input.2.operation input.1.1)
  rw [show (fun input : OrderedPairState V × GlobalAttractiveMark H =>
      applyAttractiveOperation input.2.operation input.1.1) =
      fun input =>
        (applyMark input.2.lowerProjection input.1.1.1,
          applyMark input.2.upperProjection input.1.1.2) by
    funext input
    exact applyOrderedGlobalAttractiveMark_val input]
  have hlowerProjection :
      Measurable (GlobalAttractiveMark.lowerProjection :
        GlobalAttractiveMark H → Option ↥H) :=
    measurable_of_finite _
  have hupperProjection :
      Measurable (GlobalAttractiveMark.upperProjection :
        GlobalAttractiveMark H → Option ↥H) :=
    measurable_of_finite _
  have hlowerState : Measurable
      (fun input : OrderedPairState V × GlobalAttractiveMark H =>
        input.1.1.1) :=
    (measurable_fst.comp measurable_subtype_coe).comp measurable_fst
  have hupperState : Measurable
      (fun input : OrderedPairState V × GlobalAttractiveMark H =>
        input.1.1.2) :=
    (measurable_snd.comp measurable_subtype_coe).comp measurable_fst
  exact
    ((measurable_applyMark (H := H)).comp
      (hlowerState.prodMk (hlowerProjection.comp measurable_snd))).prodMk
    ((measurable_applyMark (H := H)).comp
      (hupperState.prodMk (hupperProjection.comp measurable_snd)))

/-- One all-edge coupled post-candidate reset transition. -/
noncomputable def boundedGlobalAttractiveResetKernel
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (OrderedPairState V) (OrderedPairState V) := by
  let markKernel := boundedGlobalAttractiveMarkKernel H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel markKernel :=
    boundedGlobalAttractiveMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
      (Kernel.prodMkLeft (OrderedPairState V) markKernel))
    applyOrderedGlobalAttractiveMark

theorem boundedGlobalAttractiveResetKernel_isMarkov
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  let markKernel := boundedGlobalAttractiveMarkKernel H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel markKernel :=
    boundedGlobalAttractiveMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
        (Kernel.prodMkLeft (OrderedPairState V) markKernel))
      applyOrderedGlobalAttractiveMark)
  exact Kernel.IsMarkovKernel.map _
    measurable_applyOrderedGlobalAttractiveMark

/-- At a fixed input state, the reset kernel is the push-forward of the
explicit all-edge attractive mark PMF. -/
theorem boundedGlobalAttractiveResetKernel_apply
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state =
      ((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state).map
        (fun mark => applyOrderedGlobalAttractiveMark (state, mark))).toMeasure := by
  let markKernel := boundedGlobalAttractiveMarkKernel H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel markKernel :=
    boundedGlobalAttractiveMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  unfold boundedGlobalAttractiveResetKernel
  rw [Kernel.map_apply _ measurable_applyOrderedGlobalAttractiveMark]
  ext s hs
  let output : GlobalAttractiveMark H → OrderedPairState V :=
    fun mark => applyOrderedGlobalAttractiveMark (state, mark)
  have houtput : Measurable output :=
    measurable_applyOrderedGlobalAttractiveMark.comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_applyOrderedGlobalAttractiveMark hs]
  change _ =
    ((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state).map output).toMeasure s
  rw [show
    ((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state).map output).toMeasure s =
      (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state).toMeasure (output ⁻¹' s) from
    PMF.toMeasure_map_apply output
      (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state) s houtput hs]
  have hpre : MeasurableSet
      (applyOrderedGlobalAttractiveMark ⁻¹' s) :=
    hs.preimage (measurable_applyOrderedGlobalAttractiveMark (H := H))
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (OrderedPairState V) markKernel) hpre state

/-- At a fixed input state, the existing one-copy reset kernel is the
push-forward of its explicit all-edge mark PMF. -/
theorem boundedUniformizedResetKernel_apply_eq_markPMF
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) :
    boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal age =
      ((boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal age).map
        (fun mark => applyMark mark age)).toMeasure := by
  let markKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel markKernel :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedUniformizedResetKernel
  rw [Kernel.map_apply _ measurable_applyMark]
  ext s hs
  let output : Option ↥H → V → ℝ := fun mark => applyMark mark age
  have houtput : Measurable output :=
    measurable_applyMark.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_applyMark hs]
  change _ =
    ((boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hglobal age).map output).toMeasure s
  rw [show
    ((boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hglobal age).map output).toMeasure s =
      (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal age).toMeasure (output ⁻¹' s) from
    PMF.toMeasure_map_apply output
      (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal age) s houtput hs]
  have hpre : MeasurableSet
      ((fun input : (V → ℝ) × Option ↥H =>
        applyMark input.2 input.1) ⁻¹' s) :=
    hs.preimage measurable_applyMark
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (V → ℝ) markKernel) hpre age

omit [Fintype V] in
/-- Exact lower-coordinate PMF after the coupled reset. -/
theorem boundedGlobalAttractiveResetPMF_map_lower
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state).map
        (fun mark => applyOrderedGlobalAttractiveMark (state, mark))).map
          (fun next => next.1.1)) =
      (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal state.1.1).map
          (fun mark => applyMark mark state.1.1) := by
  let coupled := boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
    hcoefficient hhazard hanti hglobal state
  let lowerApply : Option ↥H → V → ℝ :=
    fun mark => applyMark mark state.1.1
  have hfun :
      (fun mark : GlobalAttractiveMark H =>
        (applyOrderedGlobalAttractiveMark (state, mark)).1.1) =
        lowerApply ∘ GlobalAttractiveMark.lowerProjection := by
    funext mark
    rw [show (applyOrderedGlobalAttractiveMark (state, mark)).1 =
      (applyMark mark.lowerProjection state.1.1,
        applyMark mark.upperProjection state.1.2) from
      applyOrderedGlobalAttractiveMark_val (state, mark)]
    rfl
  calc
    (coupled.map (fun mark =>
        applyOrderedGlobalAttractiveMark (state, mark))).map
          (fun next => next.1.1) =
        coupled.map
          (fun mark => (applyOrderedGlobalAttractiveMark
            (state, mark)).1.1) := by
      simpa [Function.comp_def] using
        (PMF.map_comp
          (fun mark => applyOrderedGlobalAttractiveMark (state, mark)) coupled
          (fun next => next.1.1))
    _ = coupled.map
        (lowerApply ∘ GlobalAttractiveMark.lowerProjection) := by rw [hfun]
    _ = (coupled.map GlobalAttractiveMark.lowerProjection).map lowerApply :=
      (PMF.map_comp GlobalAttractiveMark.lowerProjection coupled
        lowerApply).symm
    _ = _ := by
      rw [show coupled.map GlobalAttractiveMark.lowerProjection =
        boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
          hhazard hglobal state.1.1 from
        globalAttractiveMarkPMF_map_lowerProjection H coefficient hazard
          hcoefficient (fun u a => (hhazard u a).1) hanti state.1.1
          state.1.2 state.property.2 Λ hΛ
          ((totalIntensity_le_bound H coefficient hazard M hcoefficient
            hhazard state.1.1).trans hglobal)]

omit [Fintype V] in
/-- Exact upper-coordinate PMF after the coupled reset. -/
theorem boundedGlobalAttractiveResetPMF_map_upper
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state).map
        (fun mark => applyOrderedGlobalAttractiveMark (state, mark))).map
          (fun next => next.1.2)) =
      (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal state.1.2).map
          (fun mark => applyMark mark state.1.2) := by
  let coupled := boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
    hcoefficient hhazard hanti hglobal state
  let upperApply : Option ↥H → V → ℝ :=
    fun mark => applyMark mark state.1.2
  have hfun :
      (fun mark : GlobalAttractiveMark H =>
        (applyOrderedGlobalAttractiveMark (state, mark)).1.2) =
        upperApply ∘ GlobalAttractiveMark.upperProjection := by
    funext mark
    rw [show (applyOrderedGlobalAttractiveMark (state, mark)).1 =
      (applyMark mark.lowerProjection state.1.1,
        applyMark mark.upperProjection state.1.2) from
      applyOrderedGlobalAttractiveMark_val (state, mark)]
    rfl
  calc
    (coupled.map (fun mark =>
        applyOrderedGlobalAttractiveMark (state, mark))).map
          (fun next => next.1.2) =
        coupled.map
          (fun mark => (applyOrderedGlobalAttractiveMark
            (state, mark)).1.2) := by
      simpa [Function.comp_def] using
        (PMF.map_comp
          (fun mark => applyOrderedGlobalAttractiveMark (state, mark)) coupled
          (fun next => next.1.2))
    _ = coupled.map
        (upperApply ∘ GlobalAttractiveMark.upperProjection) := by rw [hfun]
    _ = (coupled.map GlobalAttractiveMark.upperProjection).map upperApply :=
      (PMF.map_comp GlobalAttractiveMark.upperProjection coupled
        upperApply).symm
    _ = _ := by
      rw [show coupled.map GlobalAttractiveMark.upperProjection =
        boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
          hhazard hglobal state.1.2 from
        globalAttractiveMarkPMF_map_upperProjection H coefficient hazard
          hcoefficient (fun u a => (hhazard u a).1) hanti state.1.1
          state.1.2 state.property.2 Λ hΛ
          ((totalIntensity_le_bound H coefficient hazard M hcoefficient
            hhazard state.1.1).trans hglobal)]

/-- The lower-coordinate marginal of the all-edge coupled reset kernel is
exactly the existing one-copy bounded uniformized reset kernel. -/
theorem boundedGlobalAttractiveResetKernel_map_lower
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.1) =
      boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal state.1.1 := by
  rw [boundedGlobalAttractiveResetKernel_apply,
    boundedUniformizedResetKernel_apply_eq_markPMF]
  let paired :=
    (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).map
      (fun mark => applyOrderedGlobalAttractiveMark (state, mark))
  have hlower : Measurable (fun next : OrderedPairState V => next.1.1) :=
    measurable_fst.comp measurable_subtype_coe
  change Measure.map (fun next : OrderedPairState V => next.1.1)
      paired.toMeasure = _
  rw [PMF.toMeasure_map (fun next : OrderedPairState V => next.1.1)
    paired hlower]
  exact congrArg PMF.toMeasure
    (boundedGlobalAttractiveResetPMF_map_lower H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state)

/-- The upper-coordinate marginal is the one-copy bounded uniformized reset
kernel started from the upper state. -/
theorem boundedGlobalAttractiveResetKernel_map_upper
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.2) =
      boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal state.1.2 := by
  rw [boundedGlobalAttractiveResetKernel_apply,
    boundedUniformizedResetKernel_apply_eq_markPMF]
  let paired :=
    (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).map
      (fun mark => applyOrderedGlobalAttractiveMark (state, mark))
  have hupper : Measurable (fun next : OrderedPairState V => next.1.2) :=
    measurable_snd.comp measurable_subtype_coe
  change Measure.map (fun next : OrderedPairState V => next.1.2)
      paired.toMeasure = _
  rw [PMF.toMeasure_map (fun next : OrderedPairState V => next.1.2)
    paired hupper]
  exact congrArg PMF.toMeasure
    (boundedGlobalAttractiveResetPMF_map_upper H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state)

end

end Renewal.FinitePDMP
