import Renewal.FinitePDMPResidualClock
import Renewal.RightContinuousPath

/-!
# Measurable finite approximations to the physical-time candidate cutoff

The canonical last candidate before a real time is defined by a supremum.
For stochastic arguments it is useful to have finite-history approximations.
The recursion below is measurable at every deterministic truncation and
stabilizes exactly once the truncation passes the true candidate interval.
-/

open Set MeasureTheory
open scoped Topology

namespace Renewal.FinitePDMP

noncomputable section

/-- Last candidate timestamp not exceeding `time`, among indices at most
`N`.  Index zero is the default when no later candidate has yet qualified. -/
def truncatedLastTimedCandidateIndex {A : Type*}
    (path : ℕ → A × ℝ) (time : ℝ) : ℕ → ℕ
  | 0 => 0
  | N + 1 =>
      if (path (N + 1)).2 ≤ time then N + 1
      else truncatedLastTimedCandidateIndex path time N

@[simp] theorem truncatedLastTimedCandidateIndex_zero {A : Type*}
    (path : ℕ → A × ℝ) (time : ℝ) :
    truncatedLastTimedCandidateIndex path time 0 = 0 := rfl

@[simp] theorem truncatedLastTimedCandidateIndex_succ {A : Type*}
    (path : ℕ → A × ℝ) (time : ℝ) (N : ℕ) :
    truncatedLastTimedCandidateIndex path time (N + 1) =
      if (path (N + 1)).2 ≤ time then N + 1
      else truncatedLastTimedCandidateIndex path time N := rfl

/-- Every finite cutoff approximation is jointly measurable in the timed
path and the physical observation time. -/
theorem measurable_truncatedLastTimedCandidateIndex {A : Type*}
    [MeasurableSpace A] (N : ℕ) :
    Measurable (fun pair : (ℕ → A × ℝ) × ℝ =>
      truncatedLastTimedCandidateIndex pair.1 pair.2 N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      rw [show (fun pair : (ℕ → A × ℝ) × ℝ =>
          truncatedLastTimedCandidateIndex pair.1 pair.2 (N + 1)) =
          fun pair => if (pair.1 (N + 1)).2 ≤ pair.2 then N + 1
            else truncatedLastTimedCandidateIndex pair.1 pair.2 N by rfl]
      exact Measurable.ite
        (measurableSet_le
          (((measurable_pi_apply (N + 1)).comp measurable_fst).snd)
          measurable_snd)
        measurable_const ih

/-- If the final inspected timestamp is already below the observation time,
the truncated last index is that final index. -/
theorem truncatedLastTimedCandidateIndex_eq_self_of_le {A : Type*}
    (path : ℕ → A × ℝ) (time : ℝ) (N : ℕ)
    (hN : (path N).2 ≤ time) :
    truncatedLastTimedCandidateIndex path time N = N := by
  cases N with
  | zero => rfl
  | succ N => simp [hN]

/-- On a strict candidate path, once a finite truncation passes the unique
candidate interval containing `time`, the cutoff approximation is constant
and equal to that interval's left endpoint index. -/
theorem truncatedLastTimedCandidateIndex_stabilizes {A : Type*}
    (path : ℕ → A × ℝ) (time : ℝ)
    (hstrict : StrictMono fun n => (path n).2)
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ∀ k : ℕ,
      truncatedLastTimedCandidateIndex path time (n + k) = n := by
  intro k
  induction k with
  | zero =>
      simpa using truncatedLastTimedCandidateIndex_eq_self_of_le path time n hlower
  | succ k ih =>
      rw [Nat.add_succ, truncatedLastTimedCandidateIndex_succ]
      have hfuture : time < (path (n + k + 1)).2 := by
        have hindex : n + 1 ≤ n + k + 1 := by omega
        exact hupper.trans_le (hstrict.monotone hindex)
      simp [not_le.mpr hfuture, ih]

/-- The measurable finite approximation eventually agrees with the canonical
supremum definition of the last physical-time candidate. -/
theorem truncatedLastTimedCandidateIndex_eq_last {V : Type*}
    (path : ℕ → TimedAgeState V) (time : ℝ)
    (hstrict : StrictMono fun n => (path n).2)
    (n k : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    truncatedLastTimedCandidateIndex path time (n + k) =
      lastTimedCandidateIndex path time := by
  rw [truncatedLastTimedCandidateIndex_stabilizes path time hstrict n hlower hupper k,
    lastTimedCandidateIndex_eq path hstrict n time hlower hupper]

/-- On every path possessing a strict candidate interval around `time`, the
finite measurable cutoffs converge (in fact, are eventually constant) at the
canonical last-candidate index. -/
theorem tendsto_truncatedLastTimedCandidateIndex {V : Type*}
    (path : ℕ → TimedAgeState V) (time : ℝ)
    (hstrict : StrictMono fun n => (path n).2)
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    Filter.Tendsto (fun N => truncatedLastTimedCandidateIndex path time N)
      Filter.atTop (nhds (lastTimedCandidateIndex path time)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_atTop.2 ⟨n, fun _ hN => hN⟩] with N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact (truncatedLastTimedCandidateIndex_eq_last path time hstrict n k
    hlower hupper).symm

/-- Consequently the canonical physical-time cutoff is almost-everywhere
measurable under any path law on which a strict containing candidate interval
exists almost surely. -/
theorem aemeasurable_lastTimedCandidateIndex {V : Type*} [MeasurableSpace V]
    (mu : Measure (ℕ → TimedAgeState V)) (time : ℝ)
    (hinterval : ∀ᵐ path ∂mu, ∃ n : ℕ,
      StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ time ∧ time < (path (n + 1)).2) :
    AEMeasurable (fun path => lastTimedCandidateIndex path time) mu := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun N path => truncatedLastTimedCandidateIndex path time N)
    (g := fun path => lastTimedCandidateIndex path time) ?_ ?_
  · intro N
    apply Measurable.aemeasurable
    exact (measurable_truncatedLastTimedCandidateIndex (A := V → ℝ) N).comp
      (measurable_id.prodMk (measurable_const :
        Measurable (fun _path : ℕ → TimedAgeState V => time)))
  · filter_upwards [hinterval] with path hpath
    obtain ⟨n, hstrict, hlower, hupper⟩ := hpath
    exact tendsto_truncatedLastTimedCandidateIndex path time hstrict n hlower hupper

/-- The same result at an arbitrary almost-everywhere measurable random
physical time.  In particular it applies to every finite real stopping time
once ambient measurability has been established. -/
theorem aemeasurable_lastTimedCandidateIndex_at_randomTime
    {V : Type*} [MeasurableSpace V]
    (mu : Measure (ℕ → TimedAgeState V))
    (tau : (ℕ → TimedAgeState V) → ℝ) (htau : AEMeasurable tau mu)
    (hinterval : ∀ᵐ path ∂mu, ∃ n : ℕ,
      StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ tau path ∧ tau path < (path (n + 1)).2) :
    AEMeasurable
      (fun path => lastTimedCandidateIndex path (tau path)) mu := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun N path => truncatedLastTimedCandidateIndex path (tau path) N)
    (g := fun path => lastTimedCandidateIndex path (tau path)) ?_ ?_
  · intro N
    exact (measurable_truncatedLastTimedCandidateIndex (A := V → ℝ) N).comp_aemeasurable
      (measurable_id.aemeasurable.prodMk htau)
  · filter_upwards [hinterval] with path hpath
    obtain ⟨n, hstrict, hlower, hupper⟩ := hpath
    exact tendsto_truncatedLastTimedCandidateIndex path (tau path) hstrict n
      hlower hupper

/-- The complete embedded timed state selected by a measurable random
physical-time cutoff is itself almost-everywhere measurable. -/
theorem aemeasurable_timedCandidate_at_randomTime
    {V : Type*} [MeasurableSpace V]
    (mu : Measure (ℕ → TimedAgeState V))
    (tau : (ℕ → TimedAgeState V) → ℝ) (htau : AEMeasurable tau mu)
    (hinterval : ∀ᵐ path ∂mu, ∃ n : ℕ,
      StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ tau path ∧ tau path < (path (n + 1)).2) :
    AEMeasurable (fun path =>
      path (lastTimedCandidateIndex path (tau path))) mu := by
  let cutoff := fun path : ℕ → TimedAgeState V =>
    lastTimedCandidateIndex path (tau path)
  have hcutoff : AEMeasurable cutoff mu :=
    aemeasurable_lastTimedCandidateIndex_at_randomTime mu tau htau hinterval
  exact Renewal.aemeasurable_apply_of_countable mu cutoff hcutoff
    (fun n path => path n) (fun n => measurable_pi_apply n)

end

end Renewal.FinitePDMP
