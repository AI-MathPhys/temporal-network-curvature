import Renewal.EmpiricalPathTightness
import Renewal.FinitePDMPRealTime
import Renewal.ExponentialClockTail

/-!
# Empirical-cylinder geometry of the constructed finite PDMP

This module specializes the abstract age/reset estimates to the marked
uniformized renewal trajectory.  A simultaneous hyperedge reset changes a
bounded empirical cylinder by at most the edge cardinality times `2B/d`.
Together with unit-speed aging this gives a deterministic modulus estimate
for every consistent prefix of the actual marked skeleton.
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Renewal.FinitePDMP

open EmpiricalPathTightness

/-- A simultaneous reset only changes the summands indexed by the fired
edge, hence a bounded empirical cylinder changes by at most
`2 B |edge| / d`. -/
theorem abs_cylinder_resetEdge_sub_le
    (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (edge : Hyperedge (Fin d)) (f : ℝ → ℝ) (ages : Fin d → ℝ) (B : ℝ)
    (hf : ∀ age, |f age| ≤ B) :
    |AgeHamiltonian.cylinder d f (resetEdge edge ages) -
        AgeHamiltonian.cylinder d f ages| ≤
      (2 * B / d) * edge.card := by
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hB : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hf 0)
  have hsum :
      (∑ i : Fin d, (f (resetEdge edge ages i) - f (ages i))) =
        ∑ i ∈ edge, (f (resetEdge edge ages i) - f (ages i)) := by
    symm
    apply Finset.sum_subset (by simp)
    intro i _ hi
    simp [resetEdge, hi]
  rw [show
      AgeHamiltonian.cylinder d f (resetEdge edge ages) -
          AgeHamiltonian.cylinder d f ages =
        (1 / (d : ℝ)) *
          ∑ i : Fin d, (f (resetEdge edge ages i) - f (ages i)) by
      simp only [AgeHamiltonian.cylinder, AgeHamiltonian.empiricalAverage]
      rw [Finset.sum_sub_distrib]
      ring]
  rw [hsum, abs_mul]
  calc
    |1 / (d : ℝ)| *
        |∑ i ∈ edge, (f (resetEdge edge ages i) - f (ages i))| ≤
      (1 / (d : ℝ)) * ∑ _i ∈ edge, (2 * B) := by
        rw [abs_of_pos (one_div_pos.mpr hdreal)]
        gcongr
        calc
          |∑ i ∈ edge, (f (resetEdge edge ages i) - f (ages i))| ≤
              ∑ i ∈ edge,
                |f (resetEdge edge ages i) - f (ages i)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ edge, (2 * B) := by
            gcongr with i hi
            calc
              |f (resetEdge edge ages i) - f (ages i)| ≤
                  |f (resetEdge edge ages i)| + |f (ages i)| :=
                abs_sub _ _
              _ ≤ B + B := add_le_add
                (hf (resetEdge edge ages i)) (hf (ages i))
              _ = 2 * B := by ring
    _ = (2 * B / d) * edge.card := by
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp [hdreal.ne']

/-- If every edge contains at most `K` vertices, every proposal mark changes
the empirical cylinder by at most `2BK/d`; rejected marks change it by zero. -/
theorem abs_cylinder_applyMark_sub_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (mark : Option ↥H) (f : ℝ → ℝ) (ages : Fin d → ℝ) (B : ℝ)
    (hf : ∀ age, |f age| ≤ B) :
    |AgeHamiltonian.cylinder d f (applyMark mark ages) -
        AgeHamiltonian.cylinder d f ages| ≤
      (2 * B / d) * K := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hf 0)
  have hcoef : 0 ≤ 2 * B / (d : ℝ) := by positivity
  cases mark with
  | none =>
      simpa [applyMark] using
        mul_nonneg hcoef (Nat.cast_nonneg K)
  | some edge =>
      exact (abs_cylinder_resetEdge_sub_le d hd edge f ages B hf).trans
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hcard edge) hcoef)

/-- A proposal mark preserves any nonnegative coordinate box containing the
reset value zero. -/
theorem applyMark_mem_Icc
    {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (mark : Option ↥H) (ages : V → ℝ) (upper : ℝ)
    (hupper : 0 ≤ upper)
    (hages : ∀ u, ages u ∈ Set.Icc 0 upper) :
    ∀ u, applyMark mark ages u ∈ Set.Icc 0 upper := by
  intro u
  cases mark with
  | none => simpa [applyMark] using hages u
  | some edge =>
      by_cases hu : u ∈ (edge : Hyperedge V)
      · simp [applyMark, resetEdge, hu, hupper]
      · simpa [applyMark, resetEdge, hu] using hages u

/-- Pathwise consistency required of a marked proposal skeleton: the next
post-state is obtained by aging the current post-state to the next timestamp
and applying the recorded proposal mark. -/
def MarkedSkeletonConsistent
    {d : ℕ} [DecidableEq (Fin d)] {H : Hypergraph (Fin d)}
    (path : ℕ → TimedCandidateRecord (Fin d) H) : Prop :=
  ∀ n,
    (markedPostSkeleton path (n + 1)).1 =
      applyMark (timedCandidateRecordMark (path (n + 1)))
        (ageFlow (markedPostSkeleton path n).1
          ((markedPostSkeleton path (n + 1)).2 -
            (markedPostSkeleton path n).2))

/-- Every state in the support of the exponential flow kernel is exactly the
incoming age vector aged by the observed timestamp increment. -/
theorem ae_exponentialTimedAgeFlowKernel_age_eq
    {V : Type*} [Fintype V]
    (Λ : ℝ) (state : TimedAgeState V) :
    ∀ᵐ next ∂exponentialTimedAgeFlowKernel (V := V) Λ state,
      next.1 = ageFlow state.1 (next.2 - state.2) := by
  unfold exponentialTimedAgeFlowKernel
  rw [Kernel.map_apply _ measurable_timedAgeFlow]
  have hset : MeasurableSet
      {next : TimedAgeState V |
        next.1 = ageFlow state.1 (next.2 - state.2)} := by
    exact measurableSet_eq_fun measurable_fst
      (measurable_ageFlow.comp
        (measurable_const.prodMk (measurable_snd.sub measurable_const)))
  rw [ae_map_iff measurable_timedAgeFlow.aemeasurable hset]
  apply Kernel.ae_compProd_of_ae_ae
  · exact hset.preimage measurable_timedAgeFlow
  · have hstate :
        ∀ᵐ incoming ∂
            (Kernel.id :
              Kernel (TimedAgeState V) (TimedAgeState V)) state,
          incoming = state := by
        rw [Kernel.id_apply]
        exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
    filter_upwards [hstate] with incoming hincoming
    subst incoming
    filter_upwards [] with gap
    funext u
    simp [timedAgeFlow, ageFlow]

/-- The pre-reset component of a marked proposal is the deterministic flow
from the incoming post-state over its observed timestamp increment. -/
theorem ae_boundedUniformizedTimedPreMark_age_eq
    {V : Type*} [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    ∀ᵐ pair ∂boundedUniformizedTimedPreMarkMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal state,
      pair.1.1 = ageFlow state.1 (pair.1.2 - state.2) := by
  unfold boundedUniformizedTimedPreMarkMeasure
  have hset : MeasurableSet
      {pair : TimedPreMark V H |
        pair.1.1 = ageFlow state.1 (pair.1.2 - state.2)} := by
    exact measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_ageFlow.comp
        (measurable_const.prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_const)))
  apply Measure.ae_compProd_of_ae_ae hset
  filter_upwards [ae_exponentialTimedAgeFlowKernel_age_eq Λ state]
    with flowed hflow
  filter_upwards [] with mark
  exact hflow

/-- Every record emitted by the marked record kernel is internally exact and
its retained pre-state is the flow from the incoming post-state. -/
theorem ae_boundedUniformizedTimedCandidateRecordKernel_consistent
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    ∀ᵐ record ∂boundedUniformizedTimedCandidateRecordKernel H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal state,
      (timedCandidateRecordPost record).1 =
        applyMark (timedCandidateRecordMark record)
          (ageFlow state.1
            ((timedCandidateRecordPost record).2 - state.2)) := by
  unfold boundedUniformizedTimedCandidateRecordKernel
  rw [Kernel.map_apply _ measurable_timedCandidateRecordOfPreMark]
  have hset : MeasurableSet
      {record : TimedCandidateRecord V H |
        (timedCandidateRecordPost record).1 =
          applyMark (timedCandidateRecordMark record)
            (ageFlow state.1
              ((timedCandidateRecordPost record).2 - state.2))} := by
    exact measurableSet_eq_fun
      (measurable_fst.comp measurable_timedCandidateRecordPost)
      (measurable_applyMark.comp
        ((measurable_ageFlow.comp
            (measurable_const.prodMk
              ((measurable_snd.comp measurable_timedCandidateRecordPost).sub
                measurable_const))).prodMk
          measurable_timedCandidateRecordMark))
  rw [ae_map_iff measurable_timedCandidateRecordOfPreMark.aemeasurable hset]
  unfold boundedUniformizedTimedCandidatePreMarkKernel
  let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let preMarkK := Kernel.compProd
    (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
    (Kernel.prodMkLeft (TimedAgeState V) markK)
  have hpairSet : MeasurableSet
      {pair : TimedPreMark V H |
        (timedApplyMark pair.2 pair.1).1 =
          applyMark pair.2
            (ageFlow state.1
              ((timedApplyMark pair.2 pair.1).2 - state.2))} :=
    hset.preimage measurable_timedCandidateRecordOfPreMark
  apply Kernel.ae_comp_of_ae_ae hpairSet
  filter_upwards [ae_exponentialTimedAgeFlowKernel_age_eq Λ state]
    with flowed hflow
  apply Kernel.ae_compProd_of_ae_ae hpairSet
  have hincoming :
      ∀ᵐ incoming ∂
          (Kernel.id :
            Kernel (TimedAgeState V) (TimedAgeState V)) flowed,
        incoming = flowed := by
    rw [Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton flowed)).2 rfl
  filter_upwards [hincoming] with incoming hi
  subst incoming
  filter_upwards [] with mark
  simp only [timedApplyMark]
  exact congrArg (applyMark mark) hflow

/-- The complete marked Ionescu--Tulcea trajectory satisfies the deterministic
flow/reset recursion at every proposal index almost surely. -/
theorem ae_boundedUniformizedMarkedRecordTrajectory_consistent
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      ∀ n,
        (markedPostSkeleton path (n + 1)).1 =
          applyMark (timedCandidateRecordMark (path (n + 1)))
            (ageFlow (markedPostSkeleton path n).1
              ((markedPostSkeleton path (n + 1)).2 -
                (markedPostSkeleton path n).2)) := by
  let K :=
    boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal
  let R :
      TimedCandidateRecord V H → TimedCandidateRecord V H → Prop :=
    fun current next =>
      (timedCandidateRecordPost next).1 =
        applyMark (timedCandidateRecordMark next)
          (ageFlow (timedCandidateRecordPost current).1
            ((timedCandidateRecordPost next).2 -
              (timedCandidateRecordPost current).2))
  have hR : MeasurableSet
      {pair : TimedCandidateRecord V H × TimedCandidateRecord V H |
        R pair.1 pair.2} := by
    have hcurrent : Measurable
        (fun pair : TimedCandidateRecord V H × TimedCandidateRecord V H =>
          timedCandidateRecordPost pair.1) :=
      measurable_timedCandidateRecordPost.comp measurable_fst
    have hnext : Measurable
        (fun pair : TimedCandidateRecord V H × TimedCandidateRecord V H =>
          timedCandidateRecordPost pair.2) :=
      measurable_timedCandidateRecordPost.comp measurable_snd
    have hmark : Measurable
        (fun pair : TimedCandidateRecord V H × TimedCandidateRecord V H =>
          timedCandidateRecordMark pair.2) :=
      measurable_timedCandidateRecordMark.comp measurable_snd
    have hflow : Measurable
        (fun pair : TimedCandidateRecord V H × TimedCandidateRecord V H =>
          ageFlow (timedCandidateRecordPost pair.1).1
            ((timedCandidateRecordPost pair.2).2 -
              (timedCandidateRecordPost pair.1).2)) :=
      measurable_ageFlow.comp
        (hcurrent.fst.prodMk (hnext.snd.sub hcurrent.snd))
    exact measurableSet_eq_fun hnext.fst
      (measurable_applyMark.comp (hflow.prodMk hmark))
  have hstep : ∀ current, ∀ᵐ next ∂K current, R current next := by
    intro current
    change ∀ᵐ next ∂
      boundedUniformizedTimedCandidateRecordKernel H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
          (timedCandidateRecordPost current),
      R current next
    exact ae_boundedUniformizedTimedCandidateRecordKernel_consistent
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal (timedCandidateRecordPost current)
  have hall : ∀ n, ∀ᵐ path ∂
      boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      R (path n) (path (n + 1)) := by
    intro n
    exact ae_homogeneousTrajectoryMeasure_step K
      (initialTimedCandidateRecord initial) R hR hstep n
  filter_upwards [ae_all_iff.2 hall] with path hpath
  intro n
  exact hpath n

/-- The retained post-state at index zero is exactly the supplied initial age
vector at physical time zero. -/
theorem ae_boundedUniformizedMarkedRecordTrajectory_initial_post
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient
        hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      markedPostSkeleton path 0 = (initial, 0) := by
  let K :=
    boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal
  have hzeroMap :=
    homogeneousTrajectoryMeasure_map_zero K
      (initialTimedCandidateRecord initial)
  have hstate :
      ∀ᵐ path ∂homogeneousTrajectoryMeasure K
          (initialTimedCandidateRecord initial),
        path 0 = initialTimedCandidateRecord initial := by
    apply (ae_map_iff
      (f := fun path : ℕ → TimedCandidateRecord V H => path 0)
      (measurable_pi_apply 0).aemeasurable
      (measurableSet_singleton (initialTimedCandidateRecord initial))).1
    change ∀ᵐ state ∂
      (homogeneousTrajectoryMeasure K
        (initialTimedCandidateRecord initial)).map (fun path => path 0),
      state = initialTimedCandidateRecord initial
    rw [hzeroMap]
    exact (ae_dirac_iff
      (measurableSet_singleton (initialTimedCandidateRecord initial))).2 rfl
  filter_upwards [hstate] with path hp
  change timedCandidateRecordPost (path 0) = (initial, 0)
  rw [hp]
  rfl

/-- Exponential candidate-count bound for the timestamps retained in the
actual marked record trajectory. -/
theorem boundedUniformizedMarkedRecordTrajectory_time_lower_tail_exp
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (θ T : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial).real
        {path | (markedPostSkeleton path n).2 ≤ T} ≤
      Real.exp (θ * T - (n : ℝ) * Real.log (1 + θ / Λ)) := by
  let μ :=
    boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure Λ)
  have hgapLaw :=
    boundedUniformizedMarkedRecordTrajectory_gap_law H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  have hzero :
      ∀ᵐ path ∂μ, (markedPostSkeleton path 0).2 = 0 :=
    (ae_boundedUniformizedMarkedRecordTrajectory_regular H coefficient
      hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
      initial).mono fun _ hregular => hregular.2.1
  have hcoord :
      μ.map (fun path => (markedPostSkeleton path n).2) =
        P.map (fun gap => candidateTime gap n) := by
    calc
      μ.map (fun path => (markedPostSkeleton path n).2) =
          μ.map (fun path =>
            candidateTime (markedRecordTrajectoryGap path) n) := by
        apply Measure.map_congr
        filter_upwards [hzero] with path hp
        rw [candidateTime_markedRecordTrajectoryGap]
        change (timedCandidateRecordPost (path 0)).2 = 0 at hp
        rw [hp, sub_zero]
        rfl
      _ =
          (μ.map (fun path => fun k =>
            markedRecordTrajectoryGap path k)).map
              (fun gap => candidateTime gap n) := by
        rw [Measure.map_map]
        · rfl
        · exact (measurable_pi_apply n).comp
            measurable_candidateTime_path
        · exact measurable_pi_iff.2 fun k =>
            measurable_markedRecordTrajectoryGap k
      _ = P.map (fun gap => candidateTime gap n) := by
        rw [hgapLaw]
  have hμEvent :
      μ.real {path | (markedPostSkeleton path n).2 ≤ T} =
        (μ.map (fun path => (markedPostSkeleton path n).2)).real
          {time | time ≤ T} := by
    symm
    exact map_measureReal_apply_of_aemeasurable
      ((measurable_snd.comp measurable_timedCandidateRecordPost).comp
        (measurable_pi_apply n)).aemeasurable measurableSet_Iic
  have hPEvent :
      (P.map (fun gap => candidateTime gap n)).real {time | time ≤ T} =
        P.real {gap | candidateTime gap n ≤ T} := by
    exact map_measureReal_apply_of_aemeasurable
      ((measurable_pi_apply n).comp measurable_candidateTime_path).aemeasurable
      measurableSet_Iic
  change μ.real {path | (markedPostSkeleton path n).2 ≤ T} ≤ _
  rw [hμEvent, hcoord, hPEvent]
  exact exponential_candidateTime_lower_tail_exp Λ θ T hΛ hθ n

/-- Every consistent marked prefix satisfies the exact empirical-cylinder
budget: deterministic aging costs `L` times elapsed time and at most `n`
hyperedge marks cost `2BK/d` each. -/
theorem abs_cylinder_markedPostSkeleton_sub_initial_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → TimedCandidateRecord (Fin d) H)
    (hstrict : StrictMono (fun n => (markedPostSkeleton path n).2))
    (hconsistent : MarkedSkeletonConsistent path)
    (f : ℝ → ℝ) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (n : ℕ) :
    |AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1 -
        AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| ≤
      L * ((markedPostSkeleton path n).2 -
          (markedPostSkeleton path 0).2) +
        (2 * B / d) * K * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htime :
          (markedPostSkeleton path n).2 <
            (markedPostSkeleton path (n + 1)).2 :=
        hstrict (Nat.lt_succ_self n)
      let flowed :=
        ageFlow (markedPostSkeleton path n).1
          ((markedPostSkeleton path (n + 1)).2 -
            (markedPostSkeleton path n).2)
      have hflow := abs_cylinder_ageFlow_sub_le d hd f
        (markedPostSkeleton path n).1 L
        0
        ((markedPostSkeleton path (n + 1)).2 -
          (markedPostSkeleton path n).2) hLip
      have hflow' :
          |AgeHamiltonian.cylinder d f flowed -
              AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| ≤
            L * |(markedPostSkeleton path (n + 1)).2 -
              (markedPostSkeleton path n).2| := by
        simpa [flowed, ageFlow] using hflow
      have hmark := abs_cylinder_applyMark_sub_le hd H hcard
        (timedCandidateRecordMark (path (n + 1))) f flowed B hf
      have hstep :
          |AgeHamiltonian.cylinder d f (markedPostSkeleton path (n + 1)).1 -
              AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| ≤
            L * ((markedPostSkeleton path (n + 1)).2 -
              (markedPostSkeleton path n).2) +
              (2 * B / d) * K := by
        rw [hconsistent n]
        calc
          |AgeHamiltonian.cylinder d f
                (applyMark (timedCandidateRecordMark (path (n + 1))) flowed) -
              AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| ≤
            |AgeHamiltonian.cylinder d f
                (applyMark (timedCandidateRecordMark (path (n + 1))) flowed) -
              AgeHamiltonian.cylinder d f flowed| +
              |AgeHamiltonian.cylinder d f flowed -
                AgeHamiltonian.cylinder d f
                  (markedPostSkeleton path n).1| :=
            abs_sub_le _ _ _
          _ ≤ (2 * B / d) * K +
              L * |(markedPostSkeleton path (n + 1)).2 -
                    (markedPostSkeleton path n).2| :=
            add_le_add hmark hflow'
          _ = L * ((markedPostSkeleton path (n + 1)).2 -
                (markedPostSkeleton path n).2) +
              (2 * B / d) * K := by
            rw [abs_of_pos (sub_pos.mpr htime)]
            ring
      calc
        |AgeHamiltonian.cylinder d f (markedPostSkeleton path (n + 1)).1 -
            AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| ≤
          |AgeHamiltonian.cylinder d f (markedPostSkeleton path (n + 1)).1 -
              AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| +
            |AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1 -
              AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| :=
          abs_sub_le _ _ _
        _ ≤
          (L * ((markedPostSkeleton path (n + 1)).2 -
              (markedPostSkeleton path n).2) +
            (2 * B / d) * K) +
          (L * ((markedPostSkeleton path n).2 -
              (markedPostSkeleton path 0).2) +
            (2 * B / d) * K * n) :=
          add_le_add hstep ih
        _ =
          L * ((markedPostSkeleton path (n + 1)).2 -
              (markedPostSkeleton path 0).2) +
            (2 * B / d) * K * ((n + 1 : ℕ) : ℝ) := by
          norm_num [Nat.cast_add, Nat.cast_one]
          ring

/-- The same prefix budget holds at every physical time between two
successive proposals, with the final deterministic aging segment included. -/
theorem abs_cylinder_markedRealTimeAge_sub_initial_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → TimedCandidateRecord (Fin d) H)
    (hregular : MarkedPathRegular path)
    (hconsistent : MarkedSkeletonConsistent path)
    (f : ℝ → ℝ) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (n : ℕ) (T : ℝ)
    (hlower : (markedPostSkeleton path n).2 ≤ T)
    (hupper : T < (markedPostSkeleton path (n + 1)).2) :
    |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
        AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| ≤
      L * (T - (markedPostSkeleton path 0).2) +
        (2 * B / d) * K * n := by
  have hprefix :=
    abs_cylinder_markedPostSkeleton_sub_initial_le
      hd H hcard path hregular.1 hconsistent f B L hf hLip n
  have hflow := abs_cylinder_ageFlow_sub_le d hd f
    (markedPostSkeleton path n).1 L 0
    (T - (markedPostSkeleton path n).2) hLip
  have hflow' :
      |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
          AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| ≤
        L * (T - (markedPostSkeleton path n).2) := by
    rw [markedRealTimeAge_eq_between path hregular.1 n T hlower hupper]
    simpa [ageFlow, abs_of_nonneg (sub_nonneg.mpr hlower)] using hflow
  calc
    |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
        AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| ≤
      |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
          AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1| +
        |AgeHamiltonian.cylinder d f (markedPostSkeleton path n).1 -
          AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| :=
      abs_sub_le _ _ _
    _ ≤
      L * (T - (markedPostSkeleton path n).2) +
        (L * ((markedPostSkeleton path n).2 -
            (markedPostSkeleton path 0).2) +
          (2 * B / d) * K * n) :=
      add_le_add hflow' hprefix
    _ =
      L * (T - (markedPostSkeleton path 0).2) +
        (2 * B / d) * K * n := by ring

/-- If the `N`-th proposal occurs after `T`, at most `N` proposal marks can
contribute before `T`.  This turns the actual real-time interpolation into
the deterministic aging-plus-reset modulus used by exponential tightness. -/
theorem abs_cylinder_markedRealTimeAge_le_of_time_lt
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → TimedCandidateRecord (Fin d) H)
    (hregular : MarkedPathRegular path)
    (hconsistent : MarkedSkeletonConsistent path)
    (f : ℝ → ℝ) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (N : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hNth : T < (markedPostSkeleton path N).2) :
    |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
        AgeHamiltonian.cylinder d f (markedPostSkeleton path 0).1| ≤
      L * T + (2 * B / d) * K * N := by
  obtain ⟨n, hlower, hupper⟩ := hregular.exists_interval hT
  have hnN : n < N := by
    by_contra hnot
    have hNn : N ≤ n := Nat.le_of_not_gt hnot
    have htime :
        (markedPostSkeleton path N).2 ≤
          (markedPostSkeleton path n).2 :=
      hregular.1.monotone hNn
    exact (not_lt_of_ge (htime.trans hlower)) hNth
  have hpath :=
    abs_cylinder_markedRealTimeAge_sub_initial_le
      hd H hcard path hregular hconsistent f B L hf hLip
      n T hlower hupper
  have hB : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hf 0)
  have hcoef : 0 ≤ (2 * B / (d : ℝ)) * K := by positivity
  have hncast : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hnN.le
  have hmarks :
      (2 * B / (d : ℝ)) * K * n ≤
        (2 * B / (d : ℝ)) * K * N :=
    mul_le_mul_of_nonneg_left hncast hcoef
  rw [hregular.2.1, sub_zero] at hpath
  apply hpath.trans
  gcongr

/-- Starting from nonnegative ages bounded by `A`, every post-proposal age is
between zero and `A` plus its physical timestamp. -/
theorem markedPostSkeleton_age_mem_Icc
    {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hstrict : StrictMono (fun n => (markedPostSkeleton path n).2))
    (hzero : (markedPostSkeleton path 0).2 = 0)
    (hconsistent :
      ∀ n,
        (markedPostSkeleton path (n + 1)).1 =
          applyMark (timedCandidateRecordMark (path (n + 1)))
            (ageFlow (markedPostSkeleton path n).1
              ((markedPostSkeleton path (n + 1)).2 -
                (markedPostSkeleton path n).2)))
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial :
      ∀ u, (markedPostSkeleton path 0).1 u ∈ Set.Icc 0 A) :
    ∀ n u,
      (markedPostSkeleton path n).1 u ∈
        Set.Icc 0 (A + (markedPostSkeleton path n).2) := by
  intro n
  induction n with
  | zero =>
      intro u
      simpa [hzero] using hinitial u
  | succ n ih =>
      have htime :
          (markedPostSkeleton path n).2 <
            (markedPostSkeleton path (n + 1)).2 :=
        hstrict (Nat.lt_succ_self n)
      have htime0 :
          0 ≤ (markedPostSkeleton path (n + 1)).2 := by
        have hbase :
            (markedPostSkeleton path 0).2 ≤
              (markedPostSkeleton path (n + 1)).2 :=
          hstrict.monotone (Nat.zero_le _)
        simpa [hzero] using hbase
      have hflow :
          ∀ u,
            ageFlow (markedPostSkeleton path n).1
                ((markedPostSkeleton path (n + 1)).2 -
                  (markedPostSkeleton path n).2) u ∈
              Set.Icc 0 (A + (markedPostSkeleton path (n + 1)).2) := by
        intro u
        have hu := ih u
        constructor
        · unfold ageFlow
          linarith [hu.1]
        · unfold ageFlow
          linarith [hu.2]
      rw [hconsistent n]
      exact applyMark_mem_Icc
        (timedCandidateRecordMark (path (n + 1)))
        (ageFlow (markedPostSkeleton path n).1
          ((markedPostSkeleton path (n + 1)).2 -
            (markedPostSkeleton path n).2))
        (A + (markedPostSkeleton path (n + 1)).2)
        (add_nonneg hA htime0) hflow

/-- Consequently, at every nonnegative physical time `T`, the measurable
real-time interpolation is supported in the deterministic compact interval
`[0,A+T]`. -/
theorem markedRealTimeAge_mem_Icc
    {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path)
    (hconsistent :
      ∀ n,
        (markedPostSkeleton path (n + 1)).1 =
          applyMark (timedCandidateRecordMark (path (n + 1)))
            (ageFlow (markedPostSkeleton path n).1
              ((markedPostSkeleton path (n + 1)).2 -
                (markedPostSkeleton path n).2)))
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial :
      ∀ u, (markedPostSkeleton path 0).1 u ∈ Set.Icc 0 A)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ u, markedRealTimeAge path T u ∈ Set.Icc 0 (A + T) := by
  obtain ⟨n, hlower, hupper⟩ := hregular.exists_interval hT
  have hpost :=
    markedPostSkeleton_age_mem_Icc path hregular.1 hregular.2.1
      hconsistent A hA hinitial n
  rw [markedRealTimeAge_eq_between path hregular.1 n T hlower hupper]
  intro u
  have hu := hpost u
  constructor
  · unfold ageFlow
    linarith [hu.1]
  · unfold ageFlow
    linarith [hu.2]

/-- End-to-end exponential modulus bound for a bounded Lipschitz empirical
cylinder of the constructed marked finite PDMP.  The only stochastic input
is the already identified product-exponential proposal clock; flow/reset
consistency is proved above for the same trajectory law. -/
theorem boundedUniformizedMarkedRecordTrajectory_empiricalCylinder_modulus_exp
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ)
    (f : ℝ → ℝ) (B L ε θ T : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (N : ℕ) (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hbudget :
      L * T + (2 * B / d) * K * N ≤ ε) :
    let μ :=
      boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
    μ.real
        {path |
          ε <
            |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
              AgeHamiltonian.cylinder d f
                (markedPostSkeleton path 0).1|} ≤
      Real.exp (θ * T - (N : ℝ) * Real.log (1 + θ / Λ)) := by
  dsimp only
  let μ :=
    boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  let bad : Set (ℕ → TimedCandidateRecord (Fin d) H) :=
    {path |
      ε <
        |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
          AgeHamiltonian.cylinder d f
            (markedPostSkeleton path 0).1|}
  let excessive : Set (ℕ → TimedCandidateRecord (Fin d) H) :=
    {path | (markedPostSkeleton path N).2 ≤ T}
  have hregular :
      ∀ᵐ path ∂μ, MarkedPathRegular path :=
    ae_boundedUniformizedMarkedRecordTrajectory_regular H coefficient
      hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  have hconsistent :
      ∀ᵐ path ∂μ, MarkedSkeletonConsistent path := by
    simpa [MarkedSkeletonConsistent] using
      (ae_boundedUniformizedMarkedRecordTrajectory_consistent
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial)
  have hae : bad ≤ᵐ[μ] excessive := by
    filter_upwards [hregular, hconsistent] with path hpath hpathConsistent
    intro hbad
    change ε <
      |AgeHamiltonian.cylinder d f (markedRealTimeAge path T) -
        AgeHamiltonian.cylinder d f
          (markedPostSkeleton path 0).1| at hbad
    change (markedPostSkeleton path N).2 ≤ T
    by_contra hnot
    have hNth : T < (markedPostSkeleton path N).2 :=
      lt_of_not_ge hnot
    have hbound :=
      abs_cylinder_markedRealTimeAge_le_of_time_lt hd H hcard path
        hpath hpathConsistent f B L hf hLip N T hT hNth
    linarith
  have hmeasure : μ bad ≤ μ excessive := measure_mono_ae hae
  have hreal : μ.real bad ≤ μ.real excessive := by
    exact ENNReal.toReal_mono (measure_ne_top μ excessive) hmeasure
  exact hreal.trans
    (boundedUniformizedMarkedRecordTrajectory_time_lower_tail_exp
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial θ T hθ N)

end Renewal.FinitePDMP
