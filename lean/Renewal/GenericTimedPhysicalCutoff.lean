import Renewal.FinitePDMPPhysicalCutoff
import Renewal.GlobalAttractiveTimedProcess

/-!
# Generic physical-time cutoffs for finite-mark timed trajectories

The original physical-time interpolation in `Renewal.FinitePDMP` is stated
for age vectors.  The same cutoff argument only uses the timestamp coordinate.
This file records the generic version for an arbitrary measurable physical
state, and then applies it to the all-edge attractive coupling.
-/

open Set MeasureTheory ProbabilityTheory
open scoped Topology

set_option maxHeartbeats 12000000

namespace Renewal.GeneralFinitePDMP

noncomputable section

/-- The last embedded candidate no later than physical time `T`. -/
def lastTimedCandidateIndex {A : Type*}
    (path : ℕ → TimedState A) (T : ℝ) : ℕ :=
  sSup (timedCandidateIndicesUpTo path T)

/-- Deterministic interpolation of a generic timed candidate skeleton. -/
def interpolatedPhysical {A : Type*}
    (flow : A → ℝ → A) (path : ℕ → TimedState A) (T : ℝ) : A :=
  flow (path (lastTimedCandidateIndex path T)).1
    (T - (path (lastTimedCandidateIndex path T)).2)

theorem timedCandidateIndicesUpTo_eq_Iic {A : Type*}
    (path : ℕ → TimedState A)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    timedCandidateIndicesUpTo path T = Set.Iic n := by
  ext k
  simp only [timedCandidateIndicesUpTo, Set.mem_setOf_eq, Set.mem_Iic]
  constructor
  · intro hk
    by_contra hkn
    have hnk : n < k := lt_of_not_ge hkn
    have hnext : (path (n + 1)).2 ≤ (path k).2 :=
      htime.monotone (Nat.succ_le_iff.mpr hnk)
    exact (not_lt_of_ge hk) (hupper.trans_le hnext)
  · intro hkn
    exact (htime.monotone hkn).trans hlower

theorem lastTimedCandidateIndex_eq {A : Type*}
    (path : ℕ → TimedState A)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    lastTimedCandidateIndex path T = n := by
  unfold lastTimedCandidateIndex
  rw [timedCandidateIndicesUpTo_eq_Iic path htime n T hlower hupper]
  exact csSup_Iic

theorem interpolatedPhysical_between_candidates {A : Type*}
    (flow : A → ℝ → A) (path : ℕ → TimedState A)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    interpolatedPhysical flow path T =
      flow (path n).1 (T - (path n).2) := by
  unfold interpolatedPhysical
  rw [lastTimedCandidateIndex_eq path htime n T hlower hupper]

/-- A strict, locally finite timestamp sequence starting before `T` has a
unique candidate interval containing `T`. -/
theorem exists_timedCandidate_interval {A : Type*}
    (path : ℕ → TimedState A) (T : ℝ)
    (hfinite : (timedCandidateIndicesUpTo path T).Finite)
    (hstart : (path 0).2 ≤ T) :
    ∃ n : ℕ, (path n).2 ≤ T ∧ T < (path (n + 1)).2 := by
  by_contra hexists
  have hall : ∀ n : ℕ, (path n).2 ≤ T := by
    intro n
    induction n with
    | zero => exact hstart
    | succ n ih =>
        apply le_of_not_gt
        intro hnext
        exact hexists ⟨n, ih, hnext⟩
  have heq : timedCandidateIndicesUpTo path T = Set.univ := by
    exact Set.eq_univ_of_forall hall
  have huniv : (Set.univ : Set ℕ).Finite := heq ▸ hfinite
  exact Set.infinite_univ huniv

/-- The measurable finite cutoff eventually agrees with the generic
canonical last-candidate index. -/
theorem truncatedLastTimedCandidateIndex_eq_last {A : Type*}
    (path : ℕ → TimedState A) (time : ℝ)
    (hstrict : StrictMono fun n => (path n).2)
    (n k : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    FinitePDMP.truncatedLastTimedCandidateIndex path time (n + k) =
      lastTimedCandidateIndex path time := by
  rw [FinitePDMP.truncatedLastTimedCandidateIndex_stabilizes path time hstrict
    n hlower hupper k,
    lastTimedCandidateIndex_eq path hstrict n time hlower hupper]

theorem tendsto_truncatedLastTimedCandidateIndex {A : Type*}
    (path : ℕ → TimedState A) (time : ℝ)
    (hstrict : StrictMono fun n => (path n).2)
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    Filter.Tendsto
      (fun N => FinitePDMP.truncatedLastTimedCandidateIndex path time N)
      Filter.atTop (nhds (lastTimedCandidateIndex path time)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_atTop.2 ⟨n, fun _ hN => hN⟩] with N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact (truncatedLastTimedCandidateIndex_eq_last path time hstrict n k
    hlower hupper).symm

/-- The generic canonical physical-time cutoff is almost-everywhere
measurable whenever a strict containing candidate interval exists. -/
theorem aemeasurable_lastTimedCandidateIndex {A : Type*} [MeasurableSpace A]
    (mu : Measure (ℕ → TimedState A)) (time : ℝ)
    (hinterval : ∀ᵐ path ∂mu, ∃ n : ℕ,
      StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ time ∧ time < (path (n + 1)).2) :
    AEMeasurable (fun path => lastTimedCandidateIndex path time) mu := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun N path =>
      FinitePDMP.truncatedLastTimedCandidateIndex path time N)
    (g := fun path => lastTimedCandidateIndex path time) ?_ ?_
  · intro N
    exact
      ((FinitePDMP.measurable_truncatedLastTimedCandidateIndex (A := A) N).comp
        (measurable_id.prodMk (measurable_const :
          Measurable (fun _path : ℕ → TimedState A => time)))).aemeasurable
  · filter_upwards [hinterval] with path hpath
    obtain ⟨n, hstrict, hlower, hupper⟩ := hpath
    exact tendsto_truncatedLastTimedCandidateIndex path time hstrict n
      hlower hupper

/-- A generic strict/non-explosive timed trajectory starting before `T`
possesses a measurable physical-time cutoff. -/
theorem aemeasurable_lastTimedCandidateIndex_of_regular
    {A : Type*} [MeasurableSpace A]
    (mu : Measure (ℕ → TimedState A)) (T : ℝ)
    (hregular : ∀ᵐ path ∂mu,
      StrictMono (fun n => (path n).2) ∧
        (timedCandidateIndicesUpTo path T).Finite)
    (hstart : ∀ᵐ path ∂mu, (path 0).2 ≤ T) :
    AEMeasurable (fun path => lastTimedCandidateIndex path T) mu := by
  apply aemeasurable_lastTimedCandidateIndex mu T
  filter_upwards [hregular, hstart] with path hpath hzero
  obtain ⟨n, hlower, hupper⟩ :=
    exists_timedCandidate_interval path T hpath.2 hzero
  exact ⟨n, hpath.1, hlower, hupper⟩

/-- The interpolated generic physical state is almost-everywhere measurable
under the same clock regularity hypotheses. -/
theorem aemeasurable_interpolatedPhysical_of_regular
    {A : Type*} [MeasurableSpace A]
    (flow : A → ℝ → A)
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (mu : Measure (ℕ → TimedState A)) (T : ℝ)
    (hregular : ∀ᵐ path ∂mu,
      StrictMono (fun n => (path n).2) ∧
        (timedCandidateIndicesUpTo path T).Finite)
    (hstart : ∀ᵐ path ∂mu, (path 0).2 ≤ T) :
    AEMeasurable (fun path => interpolatedPhysical flow path T) mu := by
  let cutoff := fun path : ℕ → TimedState A =>
    lastTimedCandidateIndex path T
  have hcutoff : AEMeasurable cutoff mu :=
    aemeasurable_lastTimedCandidateIndex_of_regular mu T hregular hstart
  have hstate : AEMeasurable (fun path => path (cutoff path)) mu :=
    Renewal.aemeasurable_apply_of_countable mu cutoff hcutoff
      (fun n path => path n) (fun n => measurable_pi_apply n)
  exact hflow.comp_aemeasurable
    (hstate.fst.prodMk (measurable_const.aemeasurable.sub hstate.snd))

end

end Renewal.GeneralFinitePDMP

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Physical-time ordered pair obtained by interpolating the complete
all-edge attractive timed skeleton. -/
def timedGlobalAttractivePhysicalState
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V))
    (T : ℝ) : OrderedPairState V :=
  GeneralFinitePDMP.interpolatedPhysical globalAttractiveFlow path T

/-- At every nonnegative physical time, the complete all-edge coupling has
an almost-everywhere measurable physical state. -/
theorem aemeasurable_timedGlobalAttractivePhysicalState
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    AEMeasurable
      (fun path =>
        timedGlobalAttractivePhysicalState path T)
      (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial) := by
  let μ :=
    timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  apply GeneralFinitePDMP.aemeasurable_interpolatedPhysical_of_regular
    globalAttractiveFlow measurable_globalAttractiveFlow μ T
  · filter_upwards [
      GeneralFinitePDMP.ae_timedTrajectoryMeasure_time_strictMono
        (fun state event =>
          timedGlobalAttractiveEventRate coefficient hazard state event)
        applyGlobalAttractiveEvent globalAttractiveFlow Λ hΛ
        (fun state event =>
          timedGlobalAttractiveEventRate_nonneg coefficient hazard hcoefficient
            (fun u a => (hhazard u a).1) hanti state event)
        (timedGlobalAttractiveEventRate_le H coefficient hazard M Λ
          hcoefficient hhazard hglobal)
        (fun event =>
          measurable_timedGlobalAttractiveEventRate coefficient hazard
            hhazardMeasurable event)
        (measurable_applyGlobalAttractiveEventMark (H := H))
        measurable_globalAttractiveFlow (initial, 0),
      ae_timedGlobalAttractiveTrajectory_nonexplosive H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial
      ] with path hstrict hfinite
    exact ⟨hstrict, hfinite T⟩
  · simp only [μ]
    let K :=
      timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal
    let P :=
      timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial
    letI : IsMarkovKernel K :=
      timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal
    have hzeroMap :
        P.map (fun path => path 0) = Measure.dirac (initial, 0) := by
      simpa [P, timedGlobalAttractiveTrajectoryMeasure,
        GeneralFinitePDMP.timedTrajectoryMeasure, K] using
        (FinitePDMP.homogeneousTrajectoryMeasure_map_zero K (initial, 0))
    have hzeroSet :
        MeasurableSet
          {state : GeneralFinitePDMP.TimedState (OrderedPairState V) |
            state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have hzero :
        ∀ᵐ path ∂P, (path 0).2 = 0 := by
      change ∀ᵐ path ∂P,
        path 0 ∈
          {state : GeneralFinitePDMP.TimedState (OrderedPairState V) |
            state.2 = 0}
      apply (ae_map_iff
        (f := fun path :
          ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V) => path 0)
        (measurable_pi_apply 0).aemeasurable
        hzeroSet).1
      rw [hzeroMap]
      exact (ae_dirac_iff hzeroSet).2 rfl
    change ∀ᵐ path ∂P, (path 0).2 ≤ T
    filter_upwards [hzero] with path hpath
    rw [hpath]
    exact hT

end

end Renewal.FinitePDMP
