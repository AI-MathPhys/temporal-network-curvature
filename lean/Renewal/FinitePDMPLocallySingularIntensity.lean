import Renewal.FinitePDMPLocallySingular
import Renewal.FinitePDMPStoppingDependent

/-! # Physical-time intensity semantics for locally singular finite PDMPs

This file transports the exact integrated-hazard survival law from the raw
time-changed segment to the actual reset candidate and timed transition
kernels.  Thus the recursively restarted construction has the intended
physical waiting-time law, not merely an auxiliary exponential-clock law.
-/

open scoped ENNReal MeasureTheory ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

variable {V : Type*}

/-- Selecting the event mark and resetting it do not change the physical
waiting-time survival law. -/
theorem locallySingularCandidateKernel_survival
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (locallySingularCandidateKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges age).real
        {output | T < output.1} =
      Real.exp (-locallyIntegratedIntensity H coefficient hazard age T) := by
  let marked := locallySingularMarkedSegmentKernel H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpOutput : ((ℝ × (V → ℝ)) × (↑H)) → ℝ × (V → ℝ) := fun output =>
    (output.1.1, resetEdge output.2 output.1.2)
  have hjumpMeas : Measurable jumpOutput :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_resetEdge_subtype H |>.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hset : MeasurableSet {output : ℝ × (V → ℝ) | T < output.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hpre : jumpOutput ⁻¹' {output : ℝ × (V → ℝ) | T < output.1} =
      {output : (ℝ × (V → ℝ)) × (↑H) | T < output.1.1} := by
    ext output
    rfl
  unfold locallySingularCandidateKernel
  rw [Measure.real_def, Kernel.map_apply marked hjumpMeas age,
    Measure.map_apply hjumpMeas hset, hpre]
  let segments := locallySingularSegmentKernel H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let marks := locallySingularEventMarkKernel H coefficient hazard fallback
    hcoefficient hhazard hhazardMeasurable
  let marksAfter : Kernel ((V → ℝ) × (ℝ × (V → ℝ))) (↑H) :=
    marks.comap (fun input => input.2.2) (measurable_snd.comp measurable_snd)
  letI : IsMarkovKernel segments := locallySingularSegmentKernel_isMarkov
    H coefficient hazard hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel marks := locallySingularEventMarkKernel_isMarkov
    H coefficient hazard fallback hcoefficient hhazard hhazardMeasurable
  letI : IsMarkovKernel marksAfter := by
    unfold marksAfter
    infer_instance
  have hsegmentSet : MeasurableSet
      {output : ℝ × (V → ℝ) | T < output.1} :=
    measurableSet_lt measurable_const measurable_fst
  change ((Kernel.compProd segments marksAfter) age).real
      (Prod.fst ⁻¹' {output : ℝ × (V → ℝ) | T < output.1}) = _
  change (((Kernel.compProd segments marksAfter) age)
      (Prod.fst ⁻¹' {output : ℝ × (V → ℝ) | T < output.1})).toReal = _
  rw [← Measure.map_apply measurable_fst hsegmentSet]
  rw [← Kernel.fst_apply, Kernel.fst_compProd]
  exact locallySingularSegmentKernel_survival H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges age T hT

/-- The physical timestamp increment of one timed transition has the exact
integrated-hazard survival law. -/
theorem locallySingularTimedKernel_survival
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (state : (V → ℝ) × ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges state).real
        {next | state.2 + T < next.2} =
      Real.exp (-locallyIntegratedIntensity H coefficient hazard state.1 T) := by
  let jumps := locallySingularCandidateKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpsFromTimed : Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) :=
    jumps.comap Prod.fst measurable_fst
  letI : IsMarkovKernel jumps := locallySingularCandidateKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel jumpsFromTimed := by
    unfold jumpsFromTimed
    infer_instance
  let paired := Kernel.compProd
    (Kernel.id : Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ))
    (Kernel.prodMkLeft ((V → ℝ) × ℝ) jumpsFromTimed)
  let timedOutput : (((V → ℝ) × ℝ) × (ℝ × (V → ℝ))) →
      ((V → ℝ) × ℝ) := fun pair =>
    (pair.2.2, pair.1.2 + pair.2.1)
  have htimedOutput : Measurable timedOutput :=
    (measurable_snd.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_snd))
  have hset : MeasurableSet
      {next : (V → ℝ) × ℝ | state.2 + T < next.2} :=
    measurableSet_lt measurable_const measurable_snd
  unfold locallySingularTimedKernel
  rw [Measure.real_def, Kernel.map_apply paired htimedOutput state,
    Measure.map_apply htimedOutput hset]
  have hfirst : ∀ᵐ pair ∂(paired state), pair.1 = state := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_singleton state)).1
    change ∀ᵐ first ∂(paired state).map Prod.fst, first = state
    rw [← Kernel.fst_apply, Kernel.fst_compProd, Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
  have hpre : timedOutput ⁻¹'
        {next : (V → ℝ) × ℝ | state.2 + T < next.2} =ᵐ[paired state]
      Prod.snd ⁻¹' {jump : ℝ × (V → ℝ) | T < jump.1} := by
    filter_upwards [hfirst] with pair hpair
    change (state.2 + T < pair.1.2 + pair.2.1) = (T < pair.2.1)
    apply propext
    rw [hpair]
    constructor <;> intro h <;> linarith
  rw [measure_congr hpre]
  have hjumpSet : MeasurableSet {jump : ℝ × (V → ℝ) | T < jump.1} :=
    measurableSet_lt measurable_const measurable_fst
  change (paired state).real
      (Prod.snd ⁻¹' {jump : ℝ × (V → ℝ) | T < jump.1}) = _
  change ((paired state)
      (Prod.snd ⁻¹' {jump : ℝ × (V → ℝ) | T < jump.1})).toReal = _
  rw [← Measure.map_apply measurable_snd hjumpSet]
  rw [← Kernel.snd_apply, Kernel.snd_compProd_prodMkLeft, Kernel.comp_id]
  change (jumps state.1).real {jump : ℝ × (V → ℝ) | T < jump.1} = _
  exact locallySingularCandidateKernel_survival H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges state.1 T hT

/-- Complementary physical waiting-time distribution function. -/
theorem locallySingularTimedKernel_event_by
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (state : (V → ℝ) × ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges state).real
        {next | next.2 ≤ state.2 + T} =
      1 - Real.exp
        (-locallyIntegratedIntensity H coefficient hazard state.1 T) := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let survival : Set ((V → ℝ) × ℝ) :=
    {next | state.2 + T < next.2}
  have hsurvival : MeasurableSet survival :=
    measurableSet_lt measurable_const measurable_snd
  have hsum := probReal_add_probReal_compl (μ := K state) hsurvival
  have hexact := locallySingularTimedKernel_survival H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    state T hT
  change (K state).real survival = _ at hexact
  rw [hexact] at hsum
  have hcompl : survivalᶜ = {next : (V → ℝ) × ℝ |
      next.2 ≤ state.2 + T} := by
    ext next
    simp [survival]
  rw [hcompl] at hsum
  linarith

/-- `ENNReal` form of the exact one-step survival law, convenient for kernel
disintegration and stopping-index integration. -/
theorem locallySingularTimedKernel_survival_ennreal
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (state : (V → ℝ) × ℝ) (T : ℝ) (hT : 0 ≤ T) :
    locallySingularTimedKernel H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges state
        {next | state.2 + T < next.2} =
      ENNReal.ofReal
        (Real.exp (-locallyIntegratedIntensity H coefficient hazard state.1 T)) := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  have hreal := locallySingularTimedKernel_survival H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    state T hT
  change (K state).real {next | state.2 + T < next.2} = _ at hreal
  rw [← hreal]
  exact (ENNReal.ofReal_toReal (measure_ne_top (K state) _)).symm

/-- Exact integrated-hazard survival at an arbitrary adapted jump stopping
index.  The right-hand side averages the fresh survival law from the random
stopped state over the measurable stopping atoms. -/
theorem locallySingularTrajectoryMeasure_stoppingIndex_survival
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ)
    (stop : (ℕ → ((V → ℝ) × ℝ)) → ℕ)
    (historyEvent : (n : ℕ) →
      Set ((i : Finset.Iic n) → ((V → ℝ) × ℝ)))
    (hhistory : ∀ n, MeasurableSet (historyEvent n))
    (hstop : ∀ n,
      {path : ℕ → ((V → ℝ) × ℝ) | stop path = n} =
        {path : ℕ → ((V → ℝ) × ℝ) |
          Preorder.frestrictLe n path ∈ historyEvent n})
    (T : ℝ) (hT : 0 ≤ T) :
    let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
    μ {path | (path (stop path)).2 + T < (path (stop path + 1)).2} =
      ∑' n : ℕ, ∫⁻ history in historyEvent n,
        ENNReal.ofReal (Real.exp
          (-locallyIntegratedIntensity H coefficient hazard
            (history ⟨n, by simp⟩).1 T))
        ∂(μ.map (Preorder.frestrictLe n)) := by
  dsimp only
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  let target : (n : ℕ) →
      Set (((i : Finset.Iic n) → ((V → ℝ) × ℝ)) × ((V → ℝ) × ℝ)) :=
    fun n => {pair | (pair.1 ⟨n, by simp⟩).2 + T < pair.2.2}
  have htarget : ∀ n, MeasurableSet (target n) := by
    intro n
    exact measurableSet_lt
      (((measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n)).comp
        measurable_fst).snd.add measurable_const)
      measurable_snd.snd
  have hgeneral :=
    homogeneousTrajectoryMeasureFrom_stoppingIndex_historyDependent_next
      K (Measure.dirac (initial, 0)) stop historyEvent hhistory hstop
      target htarget
  change μ {path | (path (stop path)).2 + T <
      (path (stop path + 1)).2} = _
  change homogeneousTrajectoryMeasureFrom K (Measure.dirac (initial, 0))
      {path | (path (stop path)).2 + T <
        (path (stop path + 1)).2} = _
  have hevent :
      {path : ℕ → ((V → ℝ) × ℝ) |
        (path (stop path)).2 + T < (path (stop path + 1)).2} =
      {path | (Preorder.frestrictLe (stop path) path,
        path (stop path + 1)) ∈ target (stop path)} := by
    ext path
    simp [target, Preorder.frestrictLe_apply]
  rw [hevent]
  rw [hgeneral]
  apply tsum_congr
  intro n
  apply setLIntegral_congr_fun (hhistory n)
  intro history hmem
  change K (history ⟨n, by simp⟩)
      {next | (history ⟨n, by simp⟩).2 + T < next.2} = _
  exact locallySingularTimedKernel_survival_ennreal H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    (history ⟨n, by simp⟩) T hT

/-- Given the complete finite jump history, the regular conditional survival
probability of the next physical timestamp is the exponential of minus the
integrated intensity along the freshly restarted deterministic flow.  This is
the conditional-intensity semantics of the full recursively restarted
trajectory at every deterministic jump index. -/
theorem condDistrib_locallySingularTrajectoryMeasure_survival
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
    let last : Finset.Iic n := ⟨n, by simp⟩
    ∀ᵐ history ∂μ.map (Preorder.frestrictLe n),
      (condDistrib (fun path : ℕ → ((V → ℝ) × ℝ) => path (n + 1))
          (Preorder.frestrictLe n) μ history).real
          {next | (history last).2 + T < next.2} =
        Real.exp (-locallyIntegratedIntensity H coefficient hazard
          (history last).1 T) := by
  dsimp only
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  let last : Finset.Iic n := ⟨n, by simp⟩
  have hcond := condDistrib_locallySingularTrajectoryMeasure H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    initial n
  filter_upwards [hcond] with history hhistory
  change (condDistrib (fun path : ℕ → ((V → ℝ) × ℝ) => path (n + 1))
      (Preorder.frestrictLe n) μ history).real
        {next | (history last).2 + T < next.2} = _
  rw [hhistory]
  change (K (history last)).real
      {next | (history last).2 + T < next.2} = _
  exact locallySingularTimedKernel_survival H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    (history last) T hT

end Renewal.FinitePDMP
