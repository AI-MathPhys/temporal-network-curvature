import Renewal.AgePDEDynkin

/-!
# Time-dependent pathwise Dynkin formula for scalar renewal trajectories

Weak uniqueness for the age equation is a duality argument: the terminal
observable is propagated backwards in physical time.  Consequently the
time-independent pathwise formula in `Renewal.AgePDEDynkin` is not quite
enough.  This file proves the deterministic finite-jump formula for an
observable `test age time`.

The transport assumption is deliberately stated as the derivative along an
age characteristic.  It therefore covers both the usual expression
`∂ₜ test + ∂ₐ test` and backward observables constructed directly along
characteristics, without requiring a two-variable Fréchet derivative API.
-/

open MeasureTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- Change of a time-dependent observable at candidate `j`.  Both values
are evaluated at the candidate timestamp, so only the accepted reset can
contribute. -/
def scalarAgeTimeCandidateJumpChange
    (test : ℝ → ℝ → ℝ) (path : ℕ → TimedState ℝ) (j : ℕ) : ℝ :=
  test (path (j + 1)).1 (path (j + 1)).2 -
    test
      (scalarAgeFlow (path j).1 ((path (j + 1)).2 - (path j).2))
      (path (j + 1)).2

/-- Characteristic transport contribution on a complete candidate
segment. -/
def scalarAgeTimeCandidateTransportIntegral
    (drift : ℝ → ℝ → ℝ) (path : ℕ → TimedState ℝ) (j : ℕ) : ℝ :=
  ∫ time in (path j).2..(path (j + 1)).2,
    drift (scalarAgeFlow (path j).1 (time - (path j).2)) time

/-- Characteristic transport contribution on the final, possibly
incomplete, candidate segment. -/
def scalarAgeTimeFinalTransportIntegral
    (drift : ℝ → ℝ → ℝ) (path : ℕ → TimedState ℝ)
    (n : ℕ) (time : ℝ) : ℝ :=
  ∫ s in (path n).2..time,
    drift (scalarAgeFlow (path n).1 (s - (path n).2)) s

/-- Fundamental theorem of calculus for a time-dependent observable along
one deterministic age characteristic. -/
theorem scalarAgeTime_segment_transport_identity
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (age start finish : ℝ) :
    (∫ s in start..finish,
        drift (scalarAgeFlow age (s - start)) s) =
      test (scalarAgeFlow age (finish - start)) finish -
        test age start := by
  have hintegrable : IntervalIntegrable
      (fun s => drift (scalarAgeFlow age (s - start)) s)
      volume start finish :=
    (hcontinuous age start).intervalIntegrable _ _
  simpa [scalarAgeFlow] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv age start s) hintegrable)

/-- Slab-local FTC along one age characteristic.  Derivatives are needed
only in the open physical-time slab; continuity supplies the endpoint
values.  This is the form used by backward propagators that are extended
arbitrarily outside `[0, horizon]`. -/
theorem scalarAgeTime_segment_transport_identity_on_slab
    (test drift : ℝ → ℝ → ℝ) (horizon : ℝ)
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) horizon →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hdriftContinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (age start finish : ℝ) (hstart : 0 ≤ start)
    (hfinish : finish ≤ horizon) (hle : start ≤ finish) :
    (∫ s in start..finish,
        drift (scalarAgeFlow age (s - start)) s) =
      test (scalarAgeFlow age (finish - start)) finish -
        test age start := by
  have hintegrable : IntervalIntegrable
      (fun s => drift (scalarAgeFlow age (s - start)) s)
      volume start finish :=
    (hdriftContinuous age start).intervalIntegrable _ _
  have hinterior (s : ℝ) (hs : s ∈ Set.Ioo start finish) :
      s ∈ Set.Ioo (0 : ℝ) horizon :=
    ⟨hstart.trans_lt hs.1, hs.2.trans_le hfinish⟩
  have hfund :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (hpathContinuous age start).continuousOn
      (fun s hs => hderiv age start s (hinterior s hs))
      hintegrable
  simpa [scalarAgeFlow] using hfund

/-- A complete candidate segment contributes the observable increment from
one post-candidate state to the next. -/
theorem scalarAgeTime_transport_add_jump
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ) (j : ℕ) :
    scalarAgeTimeCandidateTransportIntegral drift path j +
        scalarAgeTimeCandidateJumpChange test path j =
      test (path (j + 1)).1 (path (j + 1)).2 -
        test (path j).1 (path j).2 := by
  have hsegment := scalarAgeTime_segment_transport_identity
    test drift hderiv hcontinuous (path j).1 (path j).2 (path (j + 1)).2
  unfold scalarAgeTimeCandidateTransportIntegral
    scalarAgeTimeCandidateJumpChange
  rw [hsegment]
  ring

/-- Finite-candidate time-dependent Dynkin decomposition. -/
theorem scalarAgeTime_pathwise_dynkin_finite
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ) (n : ℕ) (time : ℝ) :
    test (scalarAgeFlow (path n).1 (time - (path n).2)) time -
        test (path 0).1 (path 0).2 =
      (∑ j ∈ Finset.range n,
        (scalarAgeTimeCandidateTransportIntegral drift path j +
          scalarAgeTimeCandidateJumpChange test path j)) +
        scalarAgeTimeFinalTransportIntegral drift path n time := by
  have hcomplete :
      (∑ j ∈ Finset.range n,
        (scalarAgeTimeCandidateTransportIntegral drift path j +
          scalarAgeTimeCandidateJumpChange test path j)) =
        test (path n).1 (path n).2 - test (path 0).1 (path 0).2 := by
    calc
      (∑ j ∈ Finset.range n,
          (scalarAgeTimeCandidateTransportIntegral drift path j +
            scalarAgeTimeCandidateJumpChange test path j)) =
          ∑ j ∈ Finset.range n,
            (test (path (j + 1)).1 (path (j + 1)).2 -
              test (path j).1 (path j).2) := by
                apply Finset.sum_congr rfl
                intro j _hj
                exact scalarAgeTime_transport_add_jump
                  test drift hderiv hcontinuous path j
      _ = test (path n).1 (path n).2 -
          test (path 0).1 (path 0).2 := by
            exact Finset.sum_range_sub
              (fun j => test (path j).1 (path j).2) n
  have hfinal := scalarAgeTime_segment_transport_identity
    test drift hderiv hcontinuous (path n).1 (path n).2 time
  unfold scalarAgeTimeFinalTransportIntegral
  rw [hcomplete, hfinal]
  ring

/-- Split version of the finite formula, with transport and jump sums
separated. -/
theorem scalarAgeTime_pathwise_dynkin_finite_split
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ) (n : ℕ) (time : ℝ) :
    test (scalarAgeFlow (path n).1 (time - (path n).2)) time -
        test (path 0).1 (path 0).2 =
      (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateTransportIntegral drift path j) +
      (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j) +
      scalarAgeTimeFinalTransportIntegral drift path n time := by
  rw [← Finset.sum_add_distrib]
  exact scalarAgeTime_pathwise_dynkin_finite
    test drift hderiv hcontinuous path n time

/-- The time-dependent finite formula for the repository's real-time
interpolation at a horizon between candidate times. -/
theorem scalarAgeTimeRealTime_pathwise_dynkin_between
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    test (scalarAgeRealTime path time) time -
        test (path 0).1 (path 0).2 =
      (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateTransportIntegral drift path j) +
      (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j) +
      scalarAgeTimeFinalTransportIntegral drift path n time := by
  rw [scalarAgeRealTime_eq_between path hstrict n time hlower hupper]
  exact scalarAgeTime_pathwise_dynkin_finite_split
    test drift hderiv hcontinuous path n time

/-- A time-dependent transport integral over a complete candidate segment
is the corresponding integral along the real-time interpolation. -/
theorem scalarAgeTimeRealTime_transportIntegral_candidateInterval
    (drift : ℝ → ℝ → ℝ) (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ) :
    (∫ time in (path j).2..(path (j + 1)).2,
        drift (scalarAgeRealTime path time) time) =
      scalarAgeTimeCandidateTransportIntegral drift path j := by
  unfold scalarAgeTimeCandidateTransportIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  have hae := ae_scalarAgeRealTime_eq_flow_on_candidateInterval
    path hstrict j
  filter_upwards [hae] with time htime
  rw [htime]

/-- The analogous identity on the final partial segment. -/
theorem scalarAgeTimeRealTime_transportIntegral_finalInterval
    (drift : ℝ → ℝ → ℝ) (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∫ s in (path n).2..time,
        drift (scalarAgeRealTime path s) s) =
      scalarAgeTimeFinalTransportIntegral drift path n time := by
  unfold scalarAgeTimeFinalTransportIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  have hae := ae_scalarAgeRealTime_eq_flow_on_finalInterval
    path hstrict n time hlower hupper
  filter_upwards [hae] with s hs
  rw [hs]

/-- All time-dependent transport pieces telescope into one physical-time
integral. -/
theorem scalarAgeTimeRealTime_transport_sum_eq_integral
    (drift : ℝ → ℝ → ℝ)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateTransportIntegral drift path j) +
      scalarAgeTimeFinalTransportIntegral drift path n time =
        ∫ s in (0 : ℝ)..time, drift (scalarAgeRealTime path s) s := by
  let field : ℝ → ℝ := fun s => drift (scalarAgeRealTime path s) s
  have hsegment (j : ℕ) : IntervalIntegrable field volume
      (path j).2 (path (j + 1)).2 := by
    have hbase : IntervalIntegrable
        (fun s => drift
          (scalarAgeFlow (path j).1 (s - (path j).2)) s)
        volume (path j).2 (path (j + 1)).2 :=
      (hcontinuous (path j).1 (path j).2).intervalIntegrable _ _
    have hae := ae_scalarAgeRealTime_eq_flow_on_candidateInterval
      path hstrict j
    apply hbase.congr_ae
    filter_upwards [hae] with s hs
    simp only [field, hs]
  have hprefix : IntervalIntegrable field volume
      (path 0).2 (path n).2 :=
    IntervalIntegrable.trans_iterate_Ico (Nat.zero_le n)
      (fun j _hj => hsegment j)
  have hfinal : IntervalIntegrable field volume (path n).2 time := by
    have hbase : IntervalIntegrable
        (fun s => drift
          (scalarAgeFlow (path n).1 (s - (path n).2)) s)
        volume (path n).2 time :=
      (hcontinuous (path n).1 (path n).2).intervalIntegrable _ _
    have hae := ae_scalarAgeRealTime_eq_flow_on_finalInterval
      path hstrict n time hlower hupper
    apply hbase.congr_ae
    filter_upwards [hae] with s hs
    simp only [field, hs]
  have hsum :
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, field s) =
          ∫ s in (path 0).2..(path n).2, field s := by
    simpa using
      (intervalIntegral.sum_integral_adjacent_intervals_Ico
        (f := field) (μ := volume) (a := fun j => (path j).2)
        (Nat.zero_le n) (fun j _hj => hsegment j))
  calc
    (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateTransportIntegral drift path j) +
        scalarAgeTimeFinalTransportIntegral drift path n time =
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, field s) +
        ∫ s in (path n).2..time, field s := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j _hj
            exact
              (scalarAgeTimeRealTime_transportIntegral_candidateInterval
                drift path hstrict j).symm
          · exact
              (scalarAgeTimeRealTime_transportIntegral_finalInterval
                drift path hstrict n time hlower hupper).symm
    _ = (∫ s in (path 0).2..(path n).2, field s) +
        ∫ s in (path n).2..time, field s := by rw [hsum]
    _ = ∫ s in (path 0).2..time, field s :=
      intervalIntegral.integral_add_adjacent_intervals hprefix hfinal
    _ = ∫ s in (0 : ℝ)..time,
        drift (scalarAgeRealTime path s) s := by
      simp [field, hzero]

/-- Canonical time-dependent pathwise Dynkin formula at a physical-time
horizon between candidates. -/
theorem scalarAgeTimeRealTime_pathwise_dynkin
    (test drift : ℝ → ℝ → ℝ)
    (hderiv : ∀ age start s,
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    test (scalarAgeRealTime path time) time -
        test (path 0).1 0 =
      (∫ s in (0 : ℝ)..time,
        drift (scalarAgeRealTime path s) s) +
      ∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j := by
  have hsplit := scalarAgeTimeRealTime_pathwise_dynkin_between
    test drift hderiv hcontinuous path hstrict n time hlower hupper
  have htransport := scalarAgeTimeRealTime_transport_sum_eq_integral
    drift hcontinuous path hzero hstrict n time hlower hupper
  rw [hzero] at hsplit
  rw [hsplit]
  linarith

/-- Slab-local time-dependent pathwise Dynkin formula.  Unlike
`scalarAgeTimeRealTime_pathwise_dynkin`, differentiability is required only
at physical times strictly between `0` and the terminal horizon. -/
theorem scalarAgeTimeRealTime_pathwise_dynkin_on_slab
    (test drift : ℝ → ℝ → ℝ) (time : ℝ)
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hdriftContinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (path : ℕ → TimedState ℝ)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ)
    (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    test (scalarAgeRealTime path time) time -
        test (path 0).1 0 =
      (∫ s in (0 : ℝ)..time,
        drift (scalarAgeRealTime path s) s) +
      ∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j := by
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hcomplete (j : ℕ) (hj : j ∈ Finset.range n) :
      scalarAgeTimeCandidateTransportIntegral drift path j +
          scalarAgeTimeCandidateJumpChange test path j =
        test (path (j + 1)).1 (path (j + 1)).2 -
          test (path j).1 (path j).2 := by
    have hjn : j < n := Finset.mem_range.mp hj
    have hfinish : (path (j + 1)).2 ≤ time :=
      (hstrict.monotone (Nat.succ_le_iff.mpr hjn)).trans hlower
    have hsegment :=
      scalarAgeTime_segment_transport_identity_on_slab
        test drift time hpathContinuous hderiv hdriftContinuous
        (path j).1 (path j).2 (path (j + 1)).2
        (hstate0 j) hfinish (hstrict.monotone (Nat.le_succ j))
    unfold scalarAgeTimeCandidateTransportIntegral
      scalarAgeTimeCandidateJumpChange
    rw [hsegment]
    ring
  have hpast :
      (∑ j ∈ Finset.range n,
        (scalarAgeTimeCandidateTransportIntegral drift path j +
          scalarAgeTimeCandidateJumpChange test path j)) =
        test (path n).1 (path n).2 -
          test (path 0).1 (path 0).2 := by
    calc
      (∑ j ∈ Finset.range n,
        (scalarAgeTimeCandidateTransportIntegral drift path j +
          scalarAgeTimeCandidateJumpChange test path j)) =
        ∑ j ∈ Finset.range n,
          (test (path (j + 1)).1 (path (j + 1)).2 -
            test (path j).1 (path j).2) :=
              Finset.sum_congr rfl hcomplete
      _ = test (path n).1 (path n).2 -
          test (path 0).1 (path 0).2 :=
            Finset.sum_range_sub
              (fun j => test (path j).1 (path j).2) n
  have hfinal :=
    scalarAgeTime_segment_transport_identity_on_slab
      test drift time hpathContinuous hderiv hdriftContinuous
      (path n).1 (path n).2 time (hstate0 n) le_rfl hlower
  have hsplit :
      test (scalarAgeFlow (path n).1 (time - (path n).2)) time -
          test (path 0).1 0 =
        (∑ j ∈ Finset.range n,
          scalarAgeTimeCandidateTransportIntegral drift path j) +
        (∑ j ∈ Finset.range n,
          scalarAgeTimeCandidateJumpChange test path j) +
        scalarAgeTimeFinalTransportIntegral drift path n time := by
    rw [← Finset.sum_add_distrib, hpast, hzero]
    unfold scalarAgeTimeFinalTransportIntegral
    rw [hfinal]
    ring
  have htransport :=
    scalarAgeTimeRealTime_transport_sum_eq_integral
      drift hdriftContinuous path hzero hstrict n time hlower hupper
  rw [scalarAgeRealTime_eq_between path hstrict n time hlower hupper]
  rw [hsplit]
  linarith

end

end Renewal.AgePDE
