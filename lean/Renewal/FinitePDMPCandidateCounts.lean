import Renewal.ExponentialRenewalCount
import Renewal.FinitePDMPClock
import Renewal.FinitePDMPIntensity
import Renewal.FinitePDMPRealTime

/-!
# Exact candidate counts for the bounded finite PDMP

The bounded uniformization trajectory has an iid exponential inter-candidate
gap sequence.  This module combines that trajectory theorem with the exact
renewal-count theorem, giving the physical-time candidate count its full
Poisson law.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*}

/-- Number of uniformization candidates by time `T` along a timed
finite-PDMP trajectory. -/
def boundedUniformizedCandidateCountAt
    (T : ℝ) (path : ℕ → TimedAgeState V) : ℕ :=
  exponentialRenewalCountAt T (timedTrajectoryGap path)

theorem measurable_boundedUniformizedCandidateCountAt (T : ℝ) :
    Measurable (boundedUniformizedCandidateCountAt (V := V) T) := by
  apply (measurable_exponentialRenewalCountAt T).comp
  apply measurable_pi_lambda
  intro n
  exact measurable_timedTrajectoryGap n

/-- On every regular candidate interval, the renewal-clock count and the
physical-time cutoff select the same embedded index. -/
theorem boundedUniformizedCandidateCountAt_eq_lastTimedCandidateIndex
    (T : ℝ) (path : ℕ → TimedAgeState V)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (hlower : (path n).2 ≤ T)
    (hupper : T < (path (n + 1)).2) :
    boundedUniformizedCandidateCountAt T path =
        lastTimedCandidateIndex path T := by
  let gap := timedTrajectoryGap path
  have hgapStrict : StrictMono (candidateTime gap) := by
    intro i j hij
    simpa [gap, candidateTime_timedTrajectoryGap, hzero] using hstrict hij
  have hevent : gap ∈ exponentialRenewalCountEvent T n := by
    constructor
    · change candidateTime gap n ≤ T
      rw [candidateTime_timedTrajectoryGap, hzero, sub_zero]
      exact hlower
    · change T < candidateTime gap (n + 1)
      rw [candidateTime_timedTrajectoryGap, hzero, sub_zero]
      exact hupper
  have hunique : ∃! m, gap ∈ exponentialRenewalCountEvent T m := by
    refine ⟨n, hevent, ?_⟩
    intro m hm
    by_contra hmn
    exact exponentialRenewalCountEvent_disjoint gap hgapStrict T
      (n := n) (m := m) (fun h => hmn h.symm)
      ⟨hevent, hm⟩
  rw [show boundedUniformizedCandidateCountAt T path = n by
    exact (exponentialRenewalCountAt_eq_of_unique T gap n hunique).2 hevent]
  exact (lastTimedCandidateIndex_eq path hstrict n T hlower hupper).symm

/-- A locally finite timed sequence starting no later than `T` has a
candidate interval containing `T`. -/
theorem exists_timedCandidate_interval_of_finite
    (path : ℕ → TimedAgeState V) (T : ℝ)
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
  have heq : timedCandidateIndicesUpTo path T = Set.univ :=
    Set.eq_univ_of_forall hall
  have huniv : (Set.univ : Set ℕ).Finite := heq ▸ hfinite
  exact Set.infinite_univ huniv

/-- The actual bounded finite-PDMP candidate count at every fixed
nonnegative horizon has the Poisson law with parameter `Λ*T`. -/
theorem boundedUniformizedTimedCandidateTrajectory_countAt_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (boundedUniformizedCandidateCountAt (V := V) T)
      (poissonMeasure ⟨Λ * T, mul_nonneg hΛ.le hT⟩)
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
        initial) := by
  let P :=
    boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient
      hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  let gap :=
    fun path : ℕ → TimedAgeState V => timedTrajectoryGap path
  have hgap : HasLaw gap
      (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) P := by
    constructor
    · exact (measurable_pi_lambda _ fun n =>
        measurable_timedTrajectoryGap n).aemeasurable
    · simpa [P, gap] using
        boundedUniformizedTimedCandidateTrajectory_gap_law H coefficient
          hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
          initial
  simpa [boundedUniformizedCandidateCountAt, gap, P] using
    hasLaw_exponentialRenewalCountAt_of_gap_law gap Λ T hΛ hT hgap

/-- Under the constructed bounded trajectory law, the measurable renewal
count agrees almost surely with the actual physical-time cutoff. -/
theorem ae_boundedUniformizedTimedCandidateTrajectory_countAt_eq_last
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ path ∂boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      boundedUniformizedCandidateCountAt T path =
        lastTimedCandidateIndex path T := by
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let P := boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient
    hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K (initial, 0)
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    have hstate : ∀ᵐ path ∂P, path 0 = (initial, 0) := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
        (initial, (0 : ℝ)), path 0 = (initial, (0 : ℝ))
      apply (ae_map_iff
        (f := fun path : ℕ → TimedAgeState V => path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initial, (0 : ℝ)))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K
        (initial, 0)).map (fun path => path 0),
        state = (initial, 0)
      rw [hzeroMap]
      exact (ae_dirac_iff
        (measurableSet_singleton (initial, 0))).2 rfl
    filter_upwards [hstate] with path hp
    rw [hp]
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using
      ae_boundedUniformizedTimedCandidateTrajectory_time_strictMono
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
  have hfinite : ∀ᵐ path ∂P,
      ∀ S : ℝ, (timedCandidateIndicesUpTo path S).Finite := by
    simpa [P] using
      ae_boundedUniformizedTimedCandidateTrajectory_nonexplosive
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
  filter_upwards [hzero, hstrict, hfinite] with path hp hpath hlocal
  obtain ⟨n, hlower, hupper⟩ :=
    exists_timedCandidate_interval_of_finite path T (hlocal T)
      (by rw [hp]; exact hT)
  exact boundedUniformizedCandidateCountAt_eq_lastTimedCandidateIndex
    T path hp hpath n hlower hupper

/-- Consequently the actual last-candidate index used by the bounded
physical-time interpolation has the exact Poisson law. -/
theorem boundedUniformizedTimedCandidateTrajectory_lastIndex_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (fun path : ℕ → TimedAgeState V =>
        lastTimedCandidateIndex path T)
      (poissonMeasure ⟨Λ * T, mul_nonneg hΛ.le hT⟩)
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
        initial) := by
  apply (boundedUniformizedTimedCandidateTrajectory_countAt_law
    H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
      hglobal initial T hT).congr
  filter_upwards [
    ae_boundedUniformizedTimedCandidateTrajectory_countAt_eq_last
      H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
        hglobal initial T hT] with path hp
  exact hp.symm

/-- Number of retained marked uniformization proposals by time `T`. -/
def boundedUniformizedMarkedRecordCountAt
    {H : Hypergraph V} (T : ℝ)
    (path : ℕ → TimedCandidateRecord V H) : ℕ :=
  exponentialRenewalCountAt T (markedRecordTrajectoryGap path)

theorem measurable_boundedUniformizedMarkedRecordCountAt
    {H : Hypergraph V} [MeasurableSpace (Option ↥H)] (T : ℝ) :
    Measurable (boundedUniformizedMarkedRecordCountAt (V := V) (H := H) T) := by
  apply (measurable_exponentialRenewalCountAt T).comp
  apply measurable_pi_lambda
  intro n
  exact measurable_markedRecordTrajectoryGap n

/-- The renewal-clock count of a regular marked proposal trajectory agrees
with the physical-time cutoff of its post-candidate skeleton. -/
theorem boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
    {H : Hypergraph V} (T : ℝ)
    (path : ℕ → TimedCandidateRecord V H)
    (hzero : (timedCandidateRecordPost (path 0)).2 = 0)
    (hstrict : StrictMono (fun n => (timedCandidateRecordPost (path n)).2))
    (n : ℕ) (hlower : (timedCandidateRecordPost (path n)).2 ≤ T)
    (hupper : T < (timedCandidateRecordPost (path (n + 1))).2) :
    boundedUniformizedMarkedRecordCountAt T path =
        lastTimedCandidateIndex
          (fun k => timedCandidateRecordPost (path k)) T := by
  let gap := markedRecordTrajectoryGap path
  have hgapStrict : StrictMono (candidateTime gap) := by
    intro i j hij
    simpa [gap, candidateTime_markedRecordTrajectoryGap, hzero] using hstrict hij
  have hevent : gap ∈ exponentialRenewalCountEvent T n := by
    constructor
    · change candidateTime gap n ≤ T
      rw [candidateTime_markedRecordTrajectoryGap, hzero, sub_zero]
      exact hlower
    · change T < candidateTime gap (n + 1)
      rw [candidateTime_markedRecordTrajectoryGap, hzero, sub_zero]
      exact hupper
  have hunique : ∃! m, gap ∈ exponentialRenewalCountEvent T m := by
    refine ⟨n, hevent, ?_⟩
    intro m hm
    by_contra hmn
    exact exponentialRenewalCountEvent_disjoint gap hgapStrict T
      (n := n) (m := m) (fun h => hmn h.symm)
      ⟨hevent, hm⟩
  rw [show boundedUniformizedMarkedRecordCountAt T path = n by
    exact (exponentialRenewalCountAt_eq_of_unique T gap n hunique).2 hevent]
  exact (lastTimedCandidateIndex_eq
    (fun k => timedCandidateRecordPost (path k)) hstrict n T
      hlower hupper).symm

/-- The proposal count used by the concrete marked real-time interpolation
has the exact Poisson law with parameter `Λ*T`. -/
theorem boundedUniformizedMarkedRecordTrajectory_countAt_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (boundedUniformizedMarkedRecordCountAt (V := V) (H := H) T)
      (poissonMeasure ⟨Λ * T, mul_nonneg hΛ.le hT⟩)
      (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  let P :=
    boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  let gap :=
    fun path : ℕ → TimedCandidateRecord V H =>
      markedRecordTrajectoryGap path
  have hgap : HasLaw gap
      (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) P := by
    constructor
    · exact (measurable_pi_lambda _ fun n =>
        measurable_markedRecordTrajectoryGap n).aemeasurable
    · simpa [P, gap] using
        boundedUniformizedMarkedRecordTrajectory_gap_law H coefficient
          hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
          initial
  simpa [boundedUniformizedMarkedRecordCountAt, gap, P] using
    hasLaw_exponentialRenewalCountAt_of_gap_law gap Λ T hΛ hT hgap

/-- The marked proposal count agrees almost surely with the canonical cutoff
of the retained post-candidate skeleton. -/
theorem ae_boundedUniformizedMarkedRecordTrajectory_countAt_eq_last
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      boundedUniformizedMarkedRecordCountAt T path =
        lastTimedCandidateIndex (markedPostSkeleton path) T := by
  have hregular :=
    ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
        hglobal initial
  filter_upwards [hregular] with path hpath
  obtain ⟨n, hlower, hupper⟩ := hpath.exists_interval hT
  exact boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
    T path hpath.2.1 hpath.1 n hlower hupper

/-- The actual marked physical-time cutoff therefore has exact
`Poisson(Λ*T)` law. -/
theorem boundedUniformizedMarkedRecordTrajectory_lastIndex_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    HasLaw
      (fun path : ℕ → TimedCandidateRecord V H =>
        lastTimedCandidateIndex (markedPostSkeleton path) T)
      (poissonMeasure ⟨Λ * T, mul_nonneg hΛ.le hT⟩)
      (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  apply (boundedUniformizedMarkedRecordTrajectory_countAt_law
    H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
      hglobal initial T hT).congr
  filter_upwards [
    ae_boundedUniformizedMarkedRecordTrajectory_countAt_eq_last
      H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
        hglobal initial T hT] with path hp
  exact hp.symm

end

end Renewal.FinitePDMP
