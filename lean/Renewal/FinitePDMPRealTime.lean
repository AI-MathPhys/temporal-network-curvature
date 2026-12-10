import Renewal.FiniteCavityPDMP
import Renewal.Cavity
import Renewal.RightContinuousPath
import Mathlib.MeasureTheory.Integral.Prod

/-! # Real-time finite renewal paths

This module turns the marked proposal skeleton into a jointly measurable
real-indexed age path.  The definition is a countable piecewise interpolation:
on the unique interval between two consecutive proposal times it follows the
deterministic age flow from the preceding post-reset state.
-/

open scoped BigOperators Interval ENNReal
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Renewal.FinitePDMP

variable {V : Type*}

def markedPostSkeleton {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) : ℕ → TimedAgeState V :=
  fun n ↦ timedCandidateRecordPost (path n)

/-- Jointly measurable real-time interpolation.  The countable sum has one
nonzero term on every regular proposal path. -/
noncomputable def markedRealTimeAge {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) (t : ℝ) (u : V) : ℝ :=
  ∑' n : ℕ,
    if (markedPostSkeleton path n).2 ≤ t ∧
        t < (markedPostSkeleton path (n + 1)).2 then
      ageFlow (markedPostSkeleton path n).1
        (t - (markedPostSkeleton path n).2) u
    else 0

theorem measurable_markedPostSkeleton
    {H : Hypergraph V} [MeasurableSpace (Option ↑H)] (n : ℕ) :
    Measurable (fun path : ℕ → TimedCandidateRecord V H ↦
      markedPostSkeleton path n) := by
  unfold markedPostSkeleton
  exact measurable_timedCandidateRecordPost.comp (measurable_pi_apply n)

theorem measurable_markedRealTimeAge
    [Fintype V] {H : Hypergraph V} [MeasurableSpace (Option ↑H)] (u : V) :
    Measurable (fun pair : (ℕ → TimedCandidateRecord V H) × ℝ ↦
      markedRealTimeAge pair.1 pair.2 u) := by
  unfold markedRealTimeAge
  apply Measurable.tsum
  intro n
  have hpost : Measurable
      (fun pair : (ℕ → TimedCandidateRecord V H) × ℝ ↦
        markedPostSkeleton pair.1 n) :=
    (measurable_markedPostSkeleton n).comp measurable_fst
  have hnext : Measurable
      (fun pair : (ℕ → TimedCandidateRecord V H) × ℝ ↦
        markedPostSkeleton pair.1 (n + 1)) :=
    (measurable_markedPostSkeleton (n + 1)).comp measurable_fst
  have hset : MeasurableSet
      {pair : (ℕ → TimedCandidateRecord V H) × ℝ |
        (markedPostSkeleton pair.1 n).2 ≤ pair.2 ∧
          pair.2 < (markedPostSkeleton pair.1 (n + 1)).2} :=
    (measurableSet_le hpost.snd measurable_snd).inter
      (measurableSet_lt measurable_snd hnext.snd)
  have hvalue : Measurable
      (fun pair : (ℕ → TimedCandidateRecord V H) × ℝ ↦
        ageFlow (markedPostSkeleton pair.1 n).1
          (pair.2 - (markedPostSkeleton pair.1 n).2) u) := by
    unfold ageFlow
    fun_prop
  exact Measurable.ite hset hvalue measurable_const

theorem measurable_markedRealTimeAge_fixed
    [Fintype V] {H : Hypergraph V} [MeasurableSpace (Option ↑H)]
    (t : ℝ) (u : V) :
    Measurable (fun path : ℕ → TimedCandidateRecord V H ↦
      markedRealTimeAge path t u) := by
  exact (measurable_markedRealTimeAge u).comp
    (measurable_id.prodMk measurable_const)

/-- The complete real-indexed marked trajectory, viewed as a random element
of the product measurable space of age paths. -/
noncomputable def markedRealTimeTrajectory {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) : ℝ → V → ℝ :=
  fun t u ↦ markedRealTimeAge path t u

theorem measurable_markedRealTimeTrajectory
    [Fintype V] {H : Hypergraph V} [MeasurableSpace (Option ↑H)] :
    Measurable (markedRealTimeTrajectory (V := V) (H := H)) := by
  apply measurable_pi_iff.2
  intro t
  apply measurable_pi_iff.2
  intro u
  exact measurable_markedRealTimeAge_fixed t u

/-- Law of the complete real-time interpolation of the bounded marked PDMP. -/
noncomputable def boundedUniformizedRealTimeTrajectoryMeasure
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) : Measure (ℝ → V → ℝ) :=
  (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial).map
    markedRealTimeTrajectory

theorem boundedUniformizedRealTimeTrajectoryMeasure_isProbability
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedRealTimeTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  unfold boundedUniformizedRealTimeTrajectoryMeasure
  letI := boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability
    H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  exact Measure.isProbabilityMeasure_map measurable_markedRealTimeTrajectory.aemeasurable

def MarkedPathRegular {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) : Prop :=
  StrictMono (fun n ↦ (markedPostSkeleton path n).2) ∧
    (markedPostSkeleton path 0).2 = 0 ∧
    Tendsto (fun n ↦ (markedPostSkeleton path n).2) atTop atTop

/-- A countable formulation of marked-path regularity.  Unlike the filter
formulation, this description makes measurability of the regular-path event
immediate. -/
def MarkedPathCountablyRegular {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) : Prop :=
  (∀ n, (markedPostSkeleton path n).2 <
      (markedPostSkeleton path (n + 1)).2) ∧
    (markedPostSkeleton path 0).2 = 0 ∧
    ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) ≤ (markedPostSkeleton path n).2

theorem markedPathCountablyRegular_iff
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H) :
    MarkedPathCountablyRegular path ↔ MarkedPathRegular path := by
  constructor
  · intro h
    have hstrict : StrictMono (fun n ↦ (markedPostSkeleton path n).2) :=
      strictMono_nat_of_lt_succ h.1
    refine ⟨hstrict, h.2.1, ?_⟩
    apply tendsto_atTop.2
    intro b
    obtain ⟨k, hk⟩ := exists_nat_ge b
    obtain ⟨n, hn⟩ := h.2.2 k
    refine eventually_atTop.2 ⟨n, ?_⟩
    intro m hm
    exact hk.trans (hn.trans (hstrict.monotone hm))
  · intro h
    refine ⟨fun n => h.1 (Nat.lt_succ_self n), h.2.1, ?_⟩
    intro k
    obtain ⟨n, hn⟩ :=
      (tendsto_atTop.1 h.2.2 (k : ℝ)).exists
    exact ⟨n, hn⟩

/-- The event that a marked proposal record has regular physical timestamps
is measurable in the product trajectory sigma algebra. -/
theorem measurableSet_markedPathCountablyRegular
    [Fintype V] {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    MeasurableSet
      {path : ℕ → TimedCandidateRecord V H |
        MarkedPathCountablyRegular path} := by
  have htime (n : ℕ) : Measurable
      (fun path : ℕ → TimedCandidateRecord V H =>
        (markedPostSkeleton path n).2) :=
    (measurable_markedPostSkeleton n).snd
  have hstrict : MeasurableSet
      {path : ℕ → TimedCandidateRecord V H |
        ∀ n, (markedPostSkeleton path n).2 <
          (markedPostSkeleton path (n + 1)).2} := by
    convert MeasurableSet.iInter fun n =>
      measurableSet_lt (htime n) (htime (n + 1)) using 1
    ext path
    simp
  have hzero : MeasurableSet
      {path : ℕ → TimedCandidateRecord V H |
        (markedPostSkeleton path 0).2 = 0} :=
    measurableSet_eq_fun (htime 0) measurable_const
  have hunbounded : MeasurableSet
      {path : ℕ → TimedCandidateRecord V H |
        ∀ k : ℕ, ∃ n : ℕ,
          (k : ℝ) ≤ (markedPostSkeleton path n).2} := by
    have hconst (k : ℕ) : Measurable
        (fun _ : ℕ → TimedCandidateRecord V H => (k : ℝ)) :=
      measurable_const
    convert MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun n =>
        measurableSet_le (hconst k) (htime n) using 1
    ext path
    simp
  change MeasurableSet
    ({path : ℕ → TimedCandidateRecord V H |
        ∀ n, (markedPostSkeleton path n).2 <
          (markedPostSkeleton path (n + 1)).2} ∩
      ({path : ℕ → TimedCandidateRecord V H |
          (markedPostSkeleton path 0).2 = 0} ∩
        {path : ℕ → TimedCandidateRecord V H |
          ∀ k : ℕ, ∃ n : ℕ,
            (k : ℝ) ≤ (markedPostSkeleton path n).2}))
  exact hstrict.inter (hzero.inter hunbounded)

theorem MarkedPathRegular.exists_interval
    {H : Hypergraph V} {path : ℕ → TimedCandidateRecord V H}
    (hregular : MarkedPathRegular path) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, (markedPostSkeleton path n).2 ≤ t ∧
      t < (markedPostSkeleton path (n + 1)).2 := by
  have hex : ∃ N : ℕ, t < (markedPostSkeleton path N).2 := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 hregular.2.2 (t + 1)).exists
    exact ⟨N, by linarith⟩
  let N := Nat.find hex
  have hN : t < (markedPostSkeleton path N).2 := Nat.find_spec hex
  have hNpos : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero] at hN
    rw [hregular.2.1] at hN
    exact (not_lt_of_ge ht) hN
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have hn' : Nat.find hex = n + 1 := by
    simpa [N, Nat.succ_eq_add_one] using hn
  refine ⟨n, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega))
  · simpa [N, hn'] using hN

theorem markedRealTimeAge_eq_between
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H)
    (hstrict : StrictMono (fun n ↦ (markedPostSkeleton path n).2))
    (n : ℕ) (t : ℝ)
    (hlower : (markedPostSkeleton path n).2 ≤ t)
    (hupper : t < (markedPostSkeleton path (n + 1)).2) :
    markedRealTimeAge path t =
      ageFlow (markedPostSkeleton path n).1
        (t - (markedPostSkeleton path n).2) := by
  funext u
  unfold markedRealTimeAge
  rw [tsum_eq_single n]
  · simp [hlower, hupper]
  · intro m hmn
    by_cases hlt : m < n
    · have htime : (markedPostSkeleton path (m + 1)).2 ≤
          (markedPostSkeleton path n).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hlt)
      simp [not_lt_of_ge (htime.trans hlower)]
    · have hnm : n < m := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hmn)
      have htime : (markedPostSkeleton path (n + 1)).2 ≤
          (markedPostSkeleton path m).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hnm)
      simp [not_le_of_gt (hupper.trans_le htime)]

theorem markedRealTimeAge_eq_interpolatedAge
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) {t : ℝ} (ht : 0 ≤ t) :
    markedRealTimeAge path t = interpolatedAge (markedPostSkeleton path) t := by
  obtain ⟨n, hlower, hupper⟩ := hregular.exists_interval ht
  rw [markedRealTimeAge_eq_between path hregular.1 n t hlower hupper,
    interpolatedAge_between_candidates (markedPostSkeleton path) hregular.1 n t hlower hupper]

/-- Before the initial timestamp, the real-time interpolation is identically
zero.  This is only a harmless convention used to put the process on all of
`ℝ`; the physical process starts at time zero. -/
theorem markedRealTimeAge_eq_zero_of_neg
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) {t : ℝ} (ht : t < 0) :
    markedRealTimeAge path t = 0 := by
  funext u
  unfold markedRealTimeAge
  have hz : (fun n : ℕ =>
      if (markedPostSkeleton path n).2 ≤ t ∧
          t < (markedPostSkeleton path (n + 1)).2 then
        ageFlow (markedPostSkeleton path n).1
          (t - (markedPostSkeleton path n).2) u
      else 0) = fun _ => 0 := by
    funext n
    have htime : 0 ≤ (markedPostSkeleton path n).2 := by
      rw [← hregular.2.1]
      exact hregular.1.monotone (Nat.zero_le n)
    simp [not_le_of_gt (ht.trans_le htime)]
  rw [hz]
  exact tsum_zero

/-- The marked real-time age vector is right-continuous at every real time on
every regular marked proposal path. -/
theorem continuousWithinAt_markedRealTimeAge_Ici
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) (t : ℝ) :
    ContinuousWithinAt (markedRealTimeAge path) (Set.Ici t) t := by
  by_cases ht : 0 ≤ t
  · obtain ⟨n, hlower, hupper⟩ := hregular.exists_interval ht
    let base : ℝ → V → ℝ := fun s =>
      ageFlow (markedPostSkeleton path n).1
        (s - (markedPostSkeleton path n).2)
    have hbefore : ∀ᶠ s in nhdsWithin t (Set.Ici t),
        s < (markedPostSkeleton path (n + 1)).2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds hupper)
    have heq : markedRealTimeAge path =ᶠ[nhdsWithin t (Set.Ici t)] base := by
      filter_upwards [hbefore, self_mem_nhdsWithin] with s hupper' hlower'
      exact markedRealTimeAge_eq_between path hregular.1 n s
        (hlower.trans hlower') hupper'
    have hbase : ContinuousAt base t :=
      (continuous_ageFlow_from_candidate
        (markedPostSkeleton path n).1
        (markedPostSkeleton path n).2).continuousAt
    change Tendsto (markedRealTimeAge path) (nhdsWithin t (Set.Ici t))
      (nhds (markedRealTimeAge path t))
    rw [markedRealTimeAge_eq_between path hregular.1 n t hlower hupper]
    exact hbase.continuousWithinAt.congr' heq.symm
  · have htneg : t < 0 := lt_of_not_ge ht
    have hbefore : ∀ᶠ s in nhdsWithin t (Set.Ici t), s < 0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds htneg)
    have heq : markedRealTimeAge path =ᶠ[nhdsWithin t (Set.Ici t)]
        (fun _ => (0 : V → ℝ)) := by
      filter_upwards [hbefore] with s hs
      exact markedRealTimeAge_eq_zero_of_neg path hregular hs
    change Tendsto (markedRealTimeAge path) (nhdsWithin t (Set.Ici t))
      (nhds (markedRealTimeAge path t))
    rw [markedRealTimeAge_eq_zero_of_neg path hregular htneg]
    exact continuousWithinAt_const.congr' heq.symm

/-- On every regular record, the physical age-vector trajectory has a finite
left limit at every strictly positive time. -/
theorem exists_tendsto_markedRealTimeAge_left
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) {t : ℝ} (ht : 0 < t) :
    ∃ left : V → ℝ,
      Tendsto (markedRealTimeAge path)
        (nhdsWithin t (Set.Iio t)) (nhds left) := by
  obtain ⟨n, hlower, hupper⟩ :=
    hregular.exists_interval ht.le
  by_cases heq : (markedPostSkeleton path n).2 = t
  · have hnzero : n ≠ 0 := by
      intro hn
      rw [hn, hregular.2.1] at heq
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnzero
    have htstamp :
        (markedPostSkeleton path (k + 1)).2 = t := by
      simpa [hk, Nat.succ_eq_add_one] using heq
    let left : V → ℝ :=
      ageFlow (markedPostSkeleton path k).1
        ((markedPostSkeleton path (k + 1)).2 -
          (markedPostSkeleton path k).2)
    refine ⟨left, ?_⟩
    have hpositive : ∀ᶠ s in nhdsWithin t (Set.Iio t), 0 ≤ s := by
      have hnear : ∀ᶠ s in nhdsWithin t (Set.Iio t), 0 < s :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Ioi_mem_nhds ht)
      exact hnear.mono fun s hs => hs.le
    have hactual :
        markedRealTimeAge path =ᶠ[nhdsWithin t (Set.Iio t)]
          interpolatedAge (markedPostSkeleton path) := by
      filter_upwards [hpositive] with s hs
      exact markedRealTimeAge_eq_interpolatedAge path hregular hs
    have hinterpolated :=
      interpolatedAge_tendsto_left_candidate
        (markedPostSkeleton path) hregular.1 k
    rw [htstamp] at hinterpolated
    have hleft : left =
        ageFlow (markedPostSkeleton path k).1
          (t - (markedPostSkeleton path k).2) := by
      simp [left, htstamp]
    rw [hleft]
    exact hinterpolated.congr' hactual.symm
  · have hlower' : (markedPostSkeleton path n).2 < t :=
      lt_of_le_of_ne hlower heq
    let base : ℝ → V → ℝ := fun s =>
      ageFlow (markedPostSkeleton path n).1
        (s - (markedPostSkeleton path n).2)
    refine ⟨base t, ?_⟩
    have hafter : ∀ᶠ s in nhdsWithin t (Set.Iio t),
        (markedPostSkeleton path n).2 ≤ s := by
      have hnear : ∀ᶠ s in nhdsWithin t (Set.Iio t),
          (markedPostSkeleton path n).2 < s :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Ioi_mem_nhds hlower')
      exact hnear.mono fun s hs => hs.le
    have hbefore : ∀ᶠ s in nhdsWithin t (Set.Iio t),
        s < (markedPostSkeleton path (n + 1)).2 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs.trans hupper
    have hactual :
        markedRealTimeAge path =ᶠ[nhdsWithin t (Set.Iio t)] base := by
      filter_upwards [hafter, hbefore] with s hsLower hsUpper
      exact markedRealTimeAge_eq_between path hregular.1 n s
        hsLower hsUpper
    exact
      (continuous_ageFlow_from_candidate
        (markedPostSkeleton path n).1
        (markedPostSkeleton path n).2).continuousAt
        |>.mono_left nhdsWithin_le_nhds
        |>.congr' hactual.symm

/-- A regular marked proposal record canonically determines a
right-continuous, real-indexed age-vector path. -/
noncomputable def markedRealTimeAgeRightContinuousPath
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) :
    Renewal.RightContinuousPath (V → ℝ) :=
  ⟨markedRealTimeAge path,
    continuousWithinAt_markedRealTimeAge_Ici path hregular⟩

@[simp] theorem markedRealTimeAgeRightContinuousPath_apply
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) (t : ℝ) :
    (markedRealTimeAgeRightContinuousPath path hregular).1 t =
      markedRealTimeAge path t := rfl

/-- The physical-time age-vector trajectory of every regular marked record,
packaged as a càdlàg path on nonnegative time. -/
noncomputable def markedRealTimeAgeCadlagPath
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) :
  Renewal.CadlagOnNonnegativePath (V → ℝ) :=
  ⟨markedRealTimeAgeRightContinuousPath path hregular,
    fun _ ht => exists_tendsto_markedRealTimeAge_left path hregular ht⟩

@[simp] theorem markedRealTimeAgeCadlagPath_apply
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) (t : ℝ) :
    (markedRealTimeAgeCadlagPath path hregular).1.1 t =
      markedRealTimeAge path t := rfl

/-- A globally defined measurable candidate for the right-continuous
age-vector path: on the measurable regular-path event it is the actual
real-time interpolation, and off that null event it is the zero path. -/
noncomputable def markedRealTimeAgeRightContinuousVersion
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) :
    Renewal.RightContinuousPath (V → ℝ) := by
  classical
  exact if h : MarkedPathCountablyRegular path then
      markedRealTimeAgeRightContinuousPath path
        ((markedPathCountablyRegular_iff path).1 h)
    else
      ⟨fun _ => 0, fun _ => continuousWithinAt_const⟩

/-- Globally defined càdlàg version of the marked age trajectory, equal to
the actual interpolation on the measurable regular-path event and equal to
the zero path off that event. -/
noncomputable def markedRealTimeAgeCadlagVersion
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) :
    Renewal.CadlagOnNonnegativePath (V → ℝ) := by
  classical
  exact if h : MarkedPathCountablyRegular path then
      markedRealTimeAgeCadlagPath path
        ((markedPathCountablyRegular_iff path).1 h)
    else
      ⟨⟨fun _ => 0, fun _ => continuousWithinAt_const⟩,
        fun _ _ => ⟨0, tendsto_const_nhds⟩⟩

theorem measurable_markedRealTimeAgeRightContinuousVersion
    [Fintype V] {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    Measurable
      (markedRealTimeAgeRightContinuousVersion (V := V) (H := H)) := by
  classical
  apply Measurable.subtype_mk
  apply measurable_pi_iff.2
  intro t
  apply measurable_pi_iff.2
  intro u
  have hmeas : Measurable (fun path : ℕ → TimedCandidateRecord V H =>
      if MarkedPathCountablyRegular path then
        markedRealTimeAge path t u
      else 0) :=
    Measurable.ite measurableSet_markedPathCountablyRegular
      (measurable_markedRealTimeAge_fixed t u) measurable_const
  convert hmeas using 1
  funext path
  by_cases h : MarkedPathCountablyRegular path
  · have hdec :
        Classical.propDecidable (MarkedPathCountablyRegular path) =
          isTrue h := Subsingleton.elim _ _
    rw [hdec, if_pos h]
    rfl
  · have hdec :
        Classical.propDecidable (MarkedPathCountablyRegular path) =
          isFalse h := Subsingleton.elim _ _
    rw [hdec, if_neg h]
    rfl

theorem measurable_markedRealTimeAgeCadlagVersion
    [Fintype V] {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    Measurable
      (markedRealTimeAgeCadlagVersion (V := V) (H := H)) := by
  classical
  have heq :
      (fun path : ℕ → TimedCandidateRecord V H =>
        (markedRealTimeAgeCadlagVersion path).1) =
      markedRealTimeAgeRightContinuousVersion := by
    funext path
    apply Subtype.ext
    funext t u
    by_cases h : MarkedPathCountablyRegular path
    · have hdec :
          Classical.propDecidable (MarkedPathCountablyRegular path) =
            isTrue h := Subsingleton.elim _ _
      rw [markedRealTimeAgeCadlagVersion,
        markedRealTimeAgeRightContinuousVersion, hdec]
      rfl
    · have hdec :
          Classical.propDecidable (MarkedPathCountablyRegular path) =
            isFalse h := Subsingleton.elim _ _
      rw [markedRealTimeAgeCadlagVersion,
        markedRealTimeAgeRightContinuousVersion, hdec]
      rfl
  have hbase :=
    measurable_markedRealTimeAgeRightContinuousVersion
      (V := V) (H := H)
  rw [← heq] at hbase
  exact Measurable.subtype_mk hbase

theorem markedRealTimeAgeRightContinuousVersion_eq
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) :
    (markedRealTimeAgeRightContinuousVersion path).1 =
      markedRealTimeAge path := by
  classical
  rw [markedRealTimeAgeRightContinuousVersion,
    dif_pos ((markedPathCountablyRegular_iff path).2 hregular)]
  rfl

theorem markedRealTimeAgeCadlagVersion_eq
    [Fintype V] {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H)
    (hregular : MarkedPathRegular path) :
    (markedRealTimeAgeCadlagVersion path).1.1 =
      markedRealTimeAge path := by
  classical
  rw [markedRealTimeAgeCadlagVersion]
  have hcount := (markedPathCountablyRegular_iff path).2 hregular
  rw [dif_pos hcount]
  rfl

theorem ae_boundedUniformizedMarkedRecordTrajectory_regular
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      MarkedPathRegular path := by
  let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let μ := boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal initial
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K
    (initialTimedCandidateRecord initial)
  have hzero : ∀ᵐ path ∂μ, (markedPostSkeleton path 0).2 = 0 := by
    have hstate : ∀ᵐ path ∂μ, path 0 = initialTimedCandidateRecord initial := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
        (initialTimedCandidateRecord initial),
        path 0 = initialTimedCandidateRecord initial
      apply (ae_map_iff
        (f := fun path : ℕ → TimedCandidateRecord V H ↦ path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initialTimedCandidateRecord initial))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K
        (initialTimedCandidateRecord initial)).map (fun path ↦ path 0),
        state = initialTimedCandidateRecord initial
      rw [hzeroMap]
      exact (ae_dirac_iff
        (measurableSet_singleton (initialTimedCandidateRecord initial))).2 rfl
    filter_upwards [hstate] with path hp
    change (timedCandidateRecordPost (path 0)).2 = 0
    simp [hp, initialTimedCandidateRecord, timedCandidateRecordPost]
  have hgapLaw := boundedUniformizedMarkedRecordTrajectory_gap_law H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedCandidateRecord V H ↦
        fun n ↦ markedRecordTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n ↦ measurable_markedRecordTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedCandidateRecord V H ↦
        fun n ↦ markedRecordTrajectoryGap path n)
      μ (Measure.infinitePi (fun _ : ℕ ↦ expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving μ
  have hclock := hq.ae (ae_exponential_candidate_clock_regular Λ hΛ)
  filter_upwards [hzero, hclock] with path hpath0 hregular
  have htime : ∀ n, candidateTime (markedRecordTrajectoryGap path) n =
      (markedPostSkeleton path n).2 := by
    intro n
    rw [candidateTime_markedRecordTrajectoryGap]
    simpa [markedPostSkeleton] using
      (show (timedCandidateRecordPost (path n)).2 -
          (timedCandidateRecordPost (path 0)).2 =
          (timedCandidateRecordPost (path n)).2 by
        rw [show (timedCandidateRecordPost (path 0)).2 = 0 by
          simpa [markedPostSkeleton] using hpath0, sub_zero])
  have hstrict : StrictMono (fun n ↦ (markedPostSkeleton path n).2) := by
    intro m n hmn
    simpa only [htime m, htime n] using hregular.1 hmn
  have hfinite (T : ℝ) : {n | (markedPostSkeleton path n).2 ≤ T}.Finite := by
    have hg := hregular.2 T
    have heq : {n | (markedPostSkeleton path n).2 ≤ T} =
        candidateIndicesUpTo (markedRecordTrajectoryGap path) T := by
      ext n
      simp only [candidateIndicesUpTo, Set.mem_setOf_eq]
      rw [htime]
    rwa [heq]
  have htend : Tendsto (fun n ↦ (markedPostSkeleton path n).2) atTop atTop := by
    apply tendsto_atTop.2
    intro T
    have hevent := (hfinite T).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hevent
    filter_upwards [hevent] with n hn
    exact le_of_not_ge hn
  exact ⟨hstrict, hpath0, htend⟩

/-- Under the constructed bounded finite-PDMP law, the complete marked
real-time age-vector trajectory is almost surely right-continuous. -/
theorem ae_boundedUniformizedMarkedRecordTrajectory_rightContinuous
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial,
      ∀ t, ContinuousWithinAt (markedRealTimeAge path) (Set.Ici t) t := by
  filter_upwards [
    ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial] with path hregular
  exact continuousWithinAt_markedRealTimeAge_Ici path hregular

section CavityIdentification

variable [Fintype V] [DecidableEq V]

def cavityIncidentBound (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (M : ℝ) (i : V) : ℝ :=
  ∑ edge ∈ H.filter (fun edge ↦ i ∈ edge),
    coefficient edge * M ^ (edge.erase i).card

omit [Fintype V] in theorem cavityIncidentFactor_nonneg_le
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M : ℝ) (i : V)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (age : V → ℝ) :
    0 ≤ incidentFactor H coefficient hazard age i ∧
      incidentFactor H coefficient hazard age i ≤
        cavityIncidentBound H coefficient M i := by
  have hM : 0 ≤ M := (hhazard i 0).1.trans (hhazard i 0).2
  constructor
  · unfold incidentFactor partnerProduct
    exact Finset.sum_nonneg fun edge _ ↦ mul_nonneg (hcoefficient edge)
      (Finset.prod_nonneg fun u _ ↦ (hhazard u (age u)).1)
  · unfold incidentFactor partnerProduct cavityIncidentBound
    apply Finset.sum_le_sum
    intro edge hedge
    apply mul_le_mul_of_nonneg_left _ (hcoefficient edge)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun u _ ↦ (hhazard u (age u)).1)
      (fun u _ ↦ (hhazard u (age u)).2)

theorem measurable_cavityKillingRate_markedRealTime
    {Hc : Hypergraph V} [MeasurableSpace (Option ↑Hc)]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (i : V) :
    Measurable (fun pair : (ℕ → TimedCandidateRecord V Hc) × ℝ ↦
      Renewal.cavityKillingRate H coefficient hazard
        (fun path s ↦ markedRealTimeAge path s) i pair.1 pair.2) := by
  unfold Renewal.cavityKillingRate Renewal.cavityIncidentFactor
    incidentFactor partnerProduct
  apply Measurable.mul
  · exact (hhazardMeasurable i).comp measurable_snd
  · apply Finset.measurable_fun_sum
    intro edge hedge
    apply Measurable.mul measurable_const
    apply Finset.measurable_fun_prod
    intro u hu
    exact (hhazardMeasurable u).comp (measurable_markedRealTimeAge u)

theorem measurable_cumulativeCavityKilling_markedRealTime
    {Hc : Hypergraph V} [MeasurableSpace (Option ↑Hc)]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (i : V) (t : ℝ) :
    Measurable (fun path : ℕ → TimedCandidateRecord V Hc ↦
      Renewal.cumulativeCavityKilling H coefficient hazard
        (fun path s ↦ markedRealTimeAge path s) i path t) := by
  unfold Renewal.cumulativeCavityKilling
  have hstrong : StronglyMeasurable
      (Function.uncurry (fun path : ℕ → TimedCandidateRecord V Hc ↦ fun s ↦
        Renewal.cavityKillingRate H coefficient hazard
          (fun path r ↦ markedRealTimeAge path r) i path s)) :=
    (measurable_cavityKillingRate_markedRealTime H coefficient hazard
      hhazardMeasurable i).stronglyMeasurable
  exact (hstrong.integral_prod_right
    ( ν := volume.restrict (Set.uIoc 0 t))).measurable

omit [Fintype V] in theorem cumulativeCavityKilling_markedRealTime_nonneg
    {Hc : Hypergraph V}
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M : ℝ) (i : V)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (path : ℕ → TimedCandidateRecord V Hc) (t : ℝ) :
    0 ≤ Renewal.cumulativeCavityKilling H coefficient hazard
      (fun path s ↦ markedRealTimeAge path s) i path t := by
  unfold Renewal.cumulativeCavityKilling
  apply integral_nonneg_of_ae
  filter_upwards [] with s
  unfold Renewal.cavityKillingRate Renewal.cavityIncidentFactor
  exact mul_nonneg (hhazard i s).1
    (cavityIncidentFactor_nonneg_le H coefficient hazard M i hcoefficient
      hhazard (markedRealTimeAge path s)).1

omit [Fintype V] [DecidableEq V] in theorem integrable_targetHazard_bounded
    (hazard : V → ℝ → ℝ) (M : ℝ)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u)) (i : V) (t : ℝ) :
    Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)) := by
  have hfinite : volume (Set.uIoc 0 t) ≠ ∞ := by
    simp [Real.volume_uIoc]
  refine Integrable.mono' (integrableOn_const (C := M) hfinite)
    (hhazardMeasurable i).aestronglyMeasurable ?_
  filter_upwards [] with s
  rw [Real.norm_eq_abs, abs_of_nonneg (hhazard i s).1]
  exact (hhazard i s).2

theorem integrable_cavityFluctuation_bounded
    {Hc : Hypergraph V} [MeasurableSpace (Option ↑Hc)]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M : ℝ) (i : V)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (path : ℕ → TimedCandidateRecord V Hc) (t : ℝ) :
    Integrable
      (fun s ↦ hazard i s *
        (Renewal.cavityIncidentFactor H coefficient hazard
          (fun path r ↦ markedRealTimeAge path r) i path s - 1))
      (volume.restrict (Set.uIoc 0 t)) := by
  let B := cavityIncidentBound H coefficient M i
  have hB : 0 ≤ B := by
    unfold B cavityIncidentBound
    have hM : 0 ≤ M := (hhazard i 0).1.trans (hhazard i 0).2
    exact Finset.sum_nonneg fun edge _ ↦
      mul_nonneg (hcoefficient edge) (pow_nonneg hM _)
  have hage (u : V) : Measurable (fun s ↦ markedRealTimeAge path s u) :=
    (measurable_markedRealTimeAge u).comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun s ↦ hazard i s *
      (Renewal.cavityIncidentFactor H coefficient hazard
        (fun path r ↦ markedRealTimeAge path r) i path s - 1)) := by
    unfold Renewal.cavityIncidentFactor incidentFactor partnerProduct
    fun_prop
  have hfinite : volume (Set.uIoc 0 t) ≠ ∞ := by
    simp [Real.volume_uIoc]
  refine Integrable.mono' (integrableOn_const (C := M * (B + 1)) hfinite)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [] with s
  have hfactor := cavityIncidentFactor_nonneg_le H coefficient hazard M i
    hcoefficient hhazard (markedRealTimeAge path s)
  have hfactor' : 0 ≤ Renewal.cavityIncidentFactor H coefficient hazard
        (fun path r ↦ markedRealTimeAge path r) i path s ∧
      Renewal.cavityIncidentFactor H coefficient hazard
        (fun path r ↦ markedRealTimeAge path r) i path s ≤ B := by
    simpa [Renewal.cavityIncidentFactor, B] using hfactor
  have habs : |Renewal.cavityIncidentFactor H coefficient hazard
      (fun path r ↦ markedRealTimeAge path r) i path s - 1| ≤ B + 1 := by
    rw [abs_le]
    constructor <;> linarith [hfactor'.1, hfactor'.2]
  have hM : 0 ≤ M := (hhazard i 0).1.trans (hhazard i 0).2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hhazard i s).1]
  exact mul_le_mul (hhazard i s).2 habs (abs_nonneg _) hM

noncomputable def boundedCavityTrajectoryMeasure
    (H : Hypergraph V) (i : V)
    [MeasurableSpace (Option ↑(cavityHypergraph H i))]
    [MeasurableSingletonClass (Option ↑(cavityHypergraph H i))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ) (hM : 0 ≤ M)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    Measure (ℕ → TimedCandidateRecord V (cavityHypergraph H i)) :=
  boundedUniformizedMarkedRecordTrajectoryMeasure (cavityHypergraph H i)
    coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
    ((cavity_totalIntensityBound_le H i coefficient M hcoefficient hM).trans hglobal)
    initial

theorem boundedCavityTrajectoryMeasure_isProbability
    (H : Hypergraph V) (i : V)
    [MeasurableSpace (Option ↑(cavityHypergraph H i))]
    [MeasurableSingletonClass (Option ↑(cavityHypergraph H i))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ) (hM : 0 ≤ M)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure (boundedCavityTrajectoryMeasure H i coefficient hazard M Λ hΛ hM
      hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  unfold boundedCavityTrajectoryMeasure
  exact boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability
    (cavityHypergraph H i) coefficient hazard M Λ hΛ hcoefficient hhazard
      hhazardMeasurable
      ((cavity_totalIntensityBound_le H i coefficient M hcoefficient hM).trans hglobal)
      initial

/-- End-to-end bounded finite-cavity Feynman--Kac theorem.  The path law is
the concrete cavity PDMP obtained by deleting focal incident edges, and the
partner trajectory is its jointly measurable real-time interpolation. -/
theorem bounded_cavity_feynmanKac_identification
    (H : Hypergraph V) (i : V)
    [MeasurableSpace (Option ↑(cavityHypergraph H i))]
    [MeasurableSingletonClass (Option ↑(cavityHypergraph H i))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ) (hM : 0 ≤ M)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (t : ℝ) :
    let μ := boundedCavityTrajectoryMeasure H i coefficient hazard M Λ hΛ hM
      hcoefficient hhazard hhazardMeasurable hglobal initial
    let partnerAge := fun path s ↦ markedRealTimeAge path s
    (μ.prod (expMeasure 1)).real
        (Renewal.cavityNoFocalEvent H coefficient hazard partnerAge i t) =
      ∫ path, Real.exp (-Renewal.cumulativeCavityKilling H coefficient hazard
        partnerAge i path t) ∂μ ∧
    (μ.prod (expMeasure 1)).real
        (Renewal.cavityNoFocalEvent H coefficient hazard partnerAge i t) =
      Renewal.targetHazardSurvival hazard i t *
        ∫ path, Real.exp (-Renewal.cumulativeCavityFluctuation H coefficient hazard
          partnerAge i path t) ∂μ := by
  dsimp only
  let μ := boundedCavityTrajectoryMeasure H i coefficient hazard M Λ hΛ hM
    hcoefficient hhazard hhazardMeasurable hglobal initial
  letI : IsProbabilityMeasure μ := boundedCavityTrajectoryMeasure_isProbability
    H i coefficient hazard M Λ hΛ hM hcoefficient hhazard hhazardMeasurable hglobal initial
  exact Renewal.exact_cavity_survival_product μ H coefficient hazard
    (fun path s ↦ markedRealTimeAge path s) i t
    (measurable_cumulativeCavityKilling_markedRealTime H coefficient hazard
      hhazardMeasurable i t)
    (fun path ↦ cumulativeCavityKilling_markedRealTime_nonneg
      H coefficient hazard M i hcoefficient hhazard path t)
    (integrable_targetHazard_bounded hazard M hhazard hhazardMeasurable i t)
    (fun path ↦ integrable_cavityFluctuation_bounded H coefficient hazard M i
      hcoefficient hhazard hhazardMeasurable path t)

end CavityIdentification

end Renewal.FinitePDMP
