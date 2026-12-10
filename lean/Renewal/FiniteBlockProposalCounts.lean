import Renewal.ExponentialRenewalCount
import Renewal.FiniteBlockProposalRecords

/-!
# Physical-time proposal counts in the finite block process

The retained finite-block proposal trajectory has already been identified
with an iid exponential gap sequence.  Composing that identification with
the exact exponential-renewal count theorem proves that its number of
proposals by every fixed nonnegative physical time has the corresponding
Poisson law.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of retained finite-block proposals by physical time `T`. -/
def timedBlockProposalRecordCountAt
    {H : Hypergraph V} (T : ℝ)
    (path : ℕ → TimedBlockProposalRecord H) : ℕ :=
  exponentialRenewalCountAt T
    (fun n => timedBlockProposalRecordGap path n)

omit [Fintype V] [DecidableEq V] in
theorem measurable_timedBlockProposalRecordCountAt
    {H : Hypergraph V} (T : ℝ)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))] :
    Measurable (timedBlockProposalRecordCountAt (H := H) T) := by
  apply (measurable_exponentialRenewalCountAt T).comp
  apply measurable_pi_lambda
  intro n
  unfold timedBlockProposalRecordGap
  exact
    (((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
      (measurable_pi_apply (n + 1))).sub
    ((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
      (measurable_pi_apply n)))

/-- Post-proposal timed skeleton extracted from the complete finite-block
records. -/
def timedBlockProposalPostSkeleton
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H) :
    ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V) :=
  fun n => timedBlockProposalRecordPost (path n)

/-- Canonical last finite-block proposal no later than physical time `T`. -/
noncomputable def lastTimedBlockProposalIndex
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H)
    (T : ℝ) : ℕ :=
  sSup {n | (timedBlockProposalPostSkeleton path n).2 ≤ T}

omit [Fintype V] [DecidableEq V] in
/-- The accumulated record gaps telescope to the actual proposal
timestamp, relative to the time-zero record. -/
theorem candidateTime_timedBlockProposalRecordGap
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H)
    (n : ℕ) :
    candidateTime (fun k => timedBlockProposalRecordGap path k) n =
      (timedBlockProposalPostSkeleton path n).2 -
        (timedBlockProposalPostSkeleton path 0).2 := by
  induction n with
  | zero => simp [candidateTime]
  | succ n ih =>
      rw [candidateTime_succ, ih]
      simp only [timedBlockProposalPostSkeleton,
        timedBlockProposalRecordGap]
      ring

omit [Fintype V] [DecidableEq V] in
/-- The canonical finite-block cutoff is the unique index bracketing the
observation time. -/
theorem lastTimedBlockProposalIndex_eq
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H)
    (hstrict : StrictMono
      (fun n => (timedBlockProposalPostSkeleton path n).2))
    (n : ℕ) (T : ℝ)
    (hlower : (timedBlockProposalPostSkeleton path n).2 ≤ T)
    (hupper : T < (timedBlockProposalPostSkeleton path (n + 1)).2) :
    lastTimedBlockProposalIndex path T = n := by
  unfold lastTimedBlockProposalIndex
  have hset :
      {k | (timedBlockProposalPostSkeleton path k).2 ≤ T} =
        Set.Iic n := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_Iic]
    constructor
    · intro hk
      by_contra hkn
      have hsucc : n + 1 ≤ k := by omega
      exact (not_lt_of_ge ((hstrict.monotone hsucc).trans hk)) hupper
    · intro hkn
      exact (hstrict.monotone hkn).trans hlower
  rw [hset]
  exact csSup_Iic

omit [Fintype V] [DecidableEq V] in
/-- On a regular proposal interval, the measurable renewal count is exactly
the physical-time cutoff of the complete finite-block record path. -/
theorem timedBlockProposalRecordCountAt_eq_lastIndex
    {H : Hypergraph V} (T : ℝ)
    (path : ℕ → TimedBlockProposalRecord H)
    (hzero : (timedBlockProposalPostSkeleton path 0).2 = 0)
    (hstrict : StrictMono
      (fun n => (timedBlockProposalPostSkeleton path n).2))
    (n : ℕ)
    (hlower : (timedBlockProposalPostSkeleton path n).2 ≤ T)
    (hupper : T < (timedBlockProposalPostSkeleton path (n + 1)).2) :
    timedBlockProposalRecordCountAt T path =
      lastTimedBlockProposalIndex path T := by
  let gap := fun k => timedBlockProposalRecordGap path k
  have hgapStrict : StrictMono (candidateTime gap) := by
    intro i j hij
    simpa [gap, candidateTime_timedBlockProposalRecordGap, hzero] using
      hstrict hij
  have hevent : gap ∈ exponentialRenewalCountEvent T n := by
    constructor
    · change candidateTime gap n ≤ T
      rw [candidateTime_timedBlockProposalRecordGap, hzero, sub_zero]
      exact hlower
    · change T < candidateTime gap (n + 1)
      rw [candidateTime_timedBlockProposalRecordGap, hzero, sub_zero]
      exact hupper
  have hunique : ∃! m, gap ∈ exponentialRenewalCountEvent T m := by
    refine ⟨n, hevent, ?_⟩
    intro m hm
    by_contra hmn
    exact exponentialRenewalCountEvent_disjoint gap hgapStrict T
      (n := n) (m := m) (fun h => hmn h.symm) ⟨hevent, hm⟩
  rw [show timedBlockProposalRecordCountAt T path = n by
    exact (exponentialRenewalCountAt_eq_of_unique T gap n hunique).2 hevent]
  exact (lastTimedBlockProposalIndex_eq path hstrict n T
    hlower hupper).symm

/-- Exact Poisson law of the physical-time proposal count in the actual
retained finite-block trajectory. -/
theorem timedBlockProposalRecordTrajectory_countAt_law
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (timedBlockProposalRecordCountAt (H := H) T)
      (poissonMeasure
        ⟨totalBlockProposalRate H qMinus residualRate * T,
          mul_nonneg hproposal.le hT⟩)
      (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial) := by
  let P :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal initial
  let gap :=
    fun path : ℕ → TimedBlockProposalRecord H =>
      fun n => timedBlockProposalRecordGap path n
  have hgap : HasLaw gap
      (Measure.infinitePi (fun _ : ℕ =>
        expMeasure
          (totalBlockProposalRate H qMinus residualRate))) P := by
    constructor
    · apply Measurable.aemeasurable
      apply measurable_pi_lambda
      intro n
      unfold gap timedBlockProposalRecordGap
      exact
        (((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply (n + 1))).sub
        ((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply n)))
    · simpa [P, gap] using
        timedBlockProposalRecordTrajectory_gap_law H coefficient hazard
          qMinus residualRate hqMinus hcoefficient hhazard
          hhazardMeasurable hanti hlowerBound hresidual hproposal initial
  simpa [timedBlockProposalRecordCountAt, gap, P] using
    hasLaw_exponentialRenewalCountAt_of_gap_law gap
      (totalBlockProposalRate H qMinus residualRate) T hproposal hT hgap

/-- Under the actual retained record law, the renewal count and the
physical-time cutoff agree almost surely. -/
theorem ae_timedBlockProposalRecordTrajectory_countAt_eq_lastIndex
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ path ∂timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial,
      timedBlockProposalRecordCountAt T path =
        lastTimedBlockProposalIndex path T := by
  let K := timedBlockProposalRecordTransitionKernel H coefficient hazard
    qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  let P := timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
    qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal initial
  let gap := fun path : ℕ → TimedBlockProposalRecord H =>
    fun n => timedBlockProposalRecordGap path n
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
        hanti hlowerBound hresidual hproposal
  have hzeroMap :=
    homogeneousTrajectoryMeasure_map_zero K
      (initialTimedBlockProposalRecord initial)
  have hzero : ∀ᵐ path ∂P,
      (timedBlockProposalPostSkeleton path 0).2 = 0 := by
    have htimeSet : MeasurableSet
        {record : TimedBlockProposalRecord H |
          (timedBlockProposalRecordPost record).2 = 0} :=
      measurableSet_eq_fun
        (measurable_snd.comp measurable_timedBlockProposalRecordPost)
        measurable_const
    change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial),
        (timedBlockProposalRecordPost (path 0)).2 = 0
    apply (ae_map_iff
      (f := fun path : ℕ → TimedBlockProposalRecord H => path 0)
      (measurable_pi_apply 0).aemeasurable htimeSet).1
    change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial)).map
        (fun path => path 0),
      (timedBlockProposalRecordPost state).2 = 0
    rw [hzeroMap]
    exact (ae_dirac_iff htimeSet).2 rfl
  have hgapMap : P.map gap =
      Measure.infinitePi (fun _ : ℕ =>
        expMeasure (totalBlockProposalRate H qMinus residualRate)) := by
    simpa [P, gap] using
      timedBlockProposalRecordTrajectory_gap_law H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard
          hhazardMeasurable hanti hlowerBound hresidual hproposal initial
  have hgapMeasurable : Measurable gap := by
    apply measurable_pi_lambda
    intro n
    dsimp [gap]
    unfold timedBlockProposalRecordGap
    fun_prop
  have hq : Measure.QuasiMeasurePreserving gap P
      (Measure.infinitePi (fun _ : ℕ =>
        expMeasure (totalBlockProposalRate H qMinus residualRate))) := by
    rw [← hgapMap]
    exact hgapMeasurable.quasiMeasurePreserving P
  have hregular := hq.ae
    (ae_exponential_candidate_clock_regular
      (totalBlockProposalRate H qMinus residualRate) hproposal)
  filter_upwards [hzero, hregular] with path hp hclock
  let n := timedBlockProposalRecordCountAt T path
  have hunique : ∃! m,
      gap path ∈ exponentialRenewalCountEvent T m :=
    exists_unique_exponentialRenewalCountEvent_of_strictMono_tendsto
      (gap path) T hT hclock.1
        (candidateTime_tendsto_atTop_of_localFinite (gap path) hclock.2)
  have hevent : gap path ∈ exponentialRenewalCountEvent T n := by
    exact (exponentialRenewalCountAt_eq_of_unique T (gap path) n
      hunique).1 rfl
  have hstrict : StrictMono
      (fun k => (timedBlockProposalPostSkeleton path k).2) := by
    intro i j hij
    have h := hclock.1 hij
    rw [candidateTime_timedBlockProposalRecordGap,
      candidateTime_timedBlockProposalRecordGap, hp, sub_zero, sub_zero] at h
    exact h
  exact timedBlockProposalRecordCountAt_eq_lastIndex T path hp hstrict n
    (by
      have h := hevent.1
      rw [candidateTime_timedBlockProposalRecordGap, hp, sub_zero] at h
      exact h)
    (by
      have h := hevent.2
      rw [candidateTime_timedBlockProposalRecordGap, hp, sub_zero] at h
      exact h)

/-- Hence the actual finite-block cutoff itself has exact Poisson law. -/
theorem timedBlockProposalRecordTrajectory_lastIndex_law
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (fun path : ℕ → TimedBlockProposalRecord H =>
        lastTimedBlockProposalIndex path T)
      (poissonMeasure
        ⟨totalBlockProposalRate H qMinus residualRate * T,
          mul_nonneg hproposal.le hT⟩)
      (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial) := by
  apply (timedBlockProposalRecordTrajectory_countAt_law H coefficient hazard
    qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial T hT).congr
  filter_upwards [
    ae_timedBlockProposalRecordTrajectory_countAt_eq_lastIndex H coefficient
      hazard qMinus residualRate hqMinus hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial T hT]
      with path hp
  exact hp.symm

end

end Renewal.FinitePDMP
