import Renewal.FinitePDMPFlowRestart
import Renewal.FinitePDMPClock

/-!
# Atomwise physical-time restart for a bounded finite PDMP

The one-step candidate restart law is integrated over an arbitrary measurable
finite-history event.  This is the exact physical-time restart identity on a
fixed cutoff atom; only the countable random-cutoff summation remains before a
fully packaged real stopping-time statement.
-/

open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {S : Type*} [MeasurableSpace S]

/-- Full finite-history disintegration with a history-dependent measurable
target for the next state. -/
theorem homogeneousTrajectoryMeasureFrom_historyDependent_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (n : ℕ)
    (target : Set (((i : Finset.Iic n) → S) × S))
    (htarget : MeasurableSet target) :
    let mu := homogeneousTrajectoryMeasureFrom K initial
    mu {path | (Preorder.frestrictLe n path, path (n + 1)) ∈ target} =
      ∫⁻ history,
        K (history ⟨n, by simp⟩) (Prod.mk history ⁻¹' target)
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let kappa : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (kappa k) := by
    dsimp [kappa]
    exact homogeneousHistoryKernel_isMarkov K k
  let mu := homogeneousTrajectoryMeasureFrom K initial
  let historyLaw := mu.map (Preorder.frestrictLe n)
  have hpair : historyLaw ⊗ₘ kappa n =
      mu.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    simpa [mu, historyLaw, homogeneousTrajectoryMeasureFrom, kappa] using
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => S) (μ₀ := initial)
        (κ := fun k => homogeneousHistoryKernel K k) (a := n))
  calc
    mu {path | (Preorder.frestrictLe n path, path (n + 1)) ∈ target} =
        (mu.map (fun path =>
          (Preorder.frestrictLe n path, path (n + 1)))) target := by
            rw [Measure.map_apply (by fun_prop) htarget]
            rfl
    _ = (historyLaw ⊗ₘ kappa n) target := by rw [hpair]
    _ = ∫⁻ history, (kappa n) history (Prod.mk history ⁻¹' target)
          ∂historyLaw := Measure.compProd_apply htarget
    _ = ∫⁻ history,
        K (history ⟨n, by simp⟩) (Prod.mk history ⁻¹' target)
          ∂historyLaw := by rfl

end

end Renewal.FinitePDMP

namespace Renewal.GeneralFinitePDMP

noncomputable section

variable {Mark A : Type*} [Fintype Mark] [MeasurableSpace A]
  [MeasurableSingletonClass A]
  [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]

/-- On any event determined by the timed candidate history through `n`, and
on which candidate `n` occurs before `time`, the joint law of survival past
`time` and the next candidate is obtained by restarting from the state flowed
to `time` and multiplying by the survival probability of the current clock. -/
theorem timedTrajectoryMeasureFrom_adaptedAtom_after_time
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial]
    (n : ℕ) (time : ℝ)
    (historyEvent : Set ((i : Finset.Iic n) → TimedState A))
    (hhistory : MeasurableSet historyEvent)
    (hbefore : ∀ history ∈ historyEvent,
      (history ⟨n, by simp⟩).2 ≤ time)
    (target : Set (TimedState A)) (htarget : MeasurableSet target) :
    let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
      hrateMeasurable happly hflow
    let mu := timedTrajectoryMeasureFrom rate reset flow Lambda hLambda hrate
      hbound hrateMeasurable happly hflow initial
    mu ({path | Preorder.frestrictLe n path ∈ historyEvent} ∩
        {path | path (n + 1) ∈
          ({next | time < next.2} ∩ target)}) =
      ∫⁻ path in {path | Preorder.frestrictLe n path ∈ historyEvent},
        K (timedFlow flow (path n) (time - (path n).2)) target *
          K (path n) {next | time < next.2} ∂mu := by
  dsimp only
  let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow
    Lambda hLambda hrate hbound hrateMeasurable happly hflow
  let mu := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  let historySet : Set (ℕ → TimedState A) :=
    {path | Preorder.frestrictLe n path ∈ historyEvent}
  let survival : Set (TimedState A) := {next | time < next.2}
  have hhistorySet : MeasurableSet historySet :=
    hhistory.preimage (by fun_prop)
  have hsurvival : MeasurableSet survival :=
    measurableSet_lt measurable_const measurable_snd
  change mu (historySet ∩ {path | path (n + 1) ∈ survival ∩ target}) =
    ∫⁻ path in historySet,
      K (timedFlow flow (path n) (time - (path n).2)) target *
        K (path n) survival ∂mu
  rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_adaptedAtom_next
    K initial n historyEvent hhistory (survival ∩ target)
      (hsurvival.inter htarget)]
  apply setLIntegral_congr_fun hhistorySet
  intro path hpath
  have hcurrent : (path n).2 ≤ time := by
    have h := hbefore (Preorder.frestrictLe n path) hpath
    simpa [Preorder.frestrictLe_apply] using h
  have hrestart :
      ProbabilityTheory.cond (K (path n)) survival =
        K (timedFlow flow (path n) (time - (path n).2)) := by
    exact cond_timedCandidateKernel_after_time_eq_restart rate reset flow
      Lambda hLambda hrate hbound hrateMeasurable happly hflow hsemigroup
      (path n) time hcurrent
  have hmul := ProbabilityTheory.cond_mul_eq_inter
    hsurvival target (K (path n))
  rw [hrestart] at hmul
  exact hmul.symm

/-- Random-time version on a fixed candidate-index atom.  The observation
time may be any measurable function of the finite history through `n`.
Conditionally on survival beyond that time, the next candidate is distributed
as a fresh candidate from the deterministically flowed stopped state. -/
theorem timedTrajectoryMeasureFrom_adaptedAtom_after_randomTime
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial]
    (n : ℕ)
    (historyEvent : Set ((i : Finset.Iic n) → TimedState A))
    (hhistory : MeasurableSet historyEvent)
    (tau : ((i : Finset.Iic n) → TimedState A) → ℝ)
    (htau : Measurable tau)
    (hbefore : ∀ history ∈ historyEvent,
      (history ⟨n, by simp⟩).2 ≤ tau history)
    (target : Set (TimedState A)) (htarget : MeasurableSet target) :
    let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
      hrateMeasurable happly hflow
    let mu := timedTrajectoryMeasureFrom rate reset flow Lambda hLambda hrate
      hbound hrateMeasurable happly hflow initial
    mu {path | Preorder.frestrictLe n path ∈ historyEvent ∧
        tau (Preorder.frestrictLe n path) < (path (n + 1)).2 ∧
        path (n + 1) ∈ target} =
      ∫⁻ history in historyEvent,
        K (timedFlow flow (history ⟨n, by simp⟩)
            (tau history - (history ⟨n, by simp⟩).2)) target *
          K (history ⟨n, by simp⟩) {next | tau history < next.2}
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow
    Lambda hLambda hrate hbound hrateMeasurable happly hflow
  let mu := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  let last : Finset.Iic n := ⟨n, by simp⟩
  let pairTarget : Set (((i : Finset.Iic n) → TimedState A) × TimedState A) :=
    {pair | pair.1 ∈ historyEvent ∧ tau pair.1 < pair.2.2 ∧ pair.2 ∈ target}
  have hpairTarget : MeasurableSet pairTarget := by
    exact (hhistory.preimage measurable_fst).inter
      ((measurableSet_lt (htau.comp measurable_fst)
        (measurable_snd.comp measurable_snd)).inter
          (htarget.preimage measurable_snd))
  change mu {path | (Preorder.frestrictLe n path, path (n + 1)) ∈ pairTarget} =
    ∫⁻ history in historyEvent,
      K (timedFlow flow (history last)
          (tau history - (history last).2)) target *
        K (history last) {next | tau history < next.2}
      ∂(mu.map (Preorder.frestrictLe n))
  rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_historyDependent_next
    K initial n pairTarget hpairTarget]
  rw [← lintegral_indicator hhistory]
  apply lintegral_congr
  intro history
  by_cases hmem : history ∈ historyEvent
  · rw [Set.indicator_of_mem hmem]
    let survival : Set (TimedState A) := {next | tau history < next.2}
    have hsurvival : MeasurableSet survival :=
      measurableSet_lt measurable_const measurable_snd
    have hfiber : Prod.mk history ⁻¹' pairTarget = survival ∩ target := by
      ext next
      simp [pairTarget, survival, hmem]
    rw [hfiber]
    have hrestart :
        ProbabilityTheory.cond (K (history last)) survival =
          K (timedFlow flow (history last)
            (tau history - (history last).2)) := by
      exact cond_timedCandidateKernel_after_time_eq_restart rate reset flow
        Lambda hLambda hrate hbound hrateMeasurable happly hflow hsemigroup
        (history last) (tau history) (hbefore history hmem)
    have hmul := ProbabilityTheory.cond_mul_eq_inter
      hsurvival target (K (history last))
    rw [hrestart] at hmul
    exact hmul.symm
  · have hfiber : Prod.mk history ⁻¹' pairTarget = ∅ := by
      ext next
      simp [pairTarget, hmem]
    rw [hfiber]
    simp [hmem]

/-- Countable physical-time restart law.  If the random candidate cutoff and
the observation time have measurable finite-history representations on every
cutoff atom, the exact atomwise restart identities sum to the law of the first
candidate after the random physical time. -/
theorem timedTrajectoryMeasureFrom_stoppingCutoff_after_randomTime
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial]
    (cutoff : (ℕ → TimedState A) → ℕ)
    (historyEvent : (n : ℕ) → Set ((i : Finset.Iic n) → TimedState A))
    (hhistory : ∀ n, MeasurableSet (historyEvent n))
    (tau : (n : ℕ) → ((i : Finset.Iic n) → TimedState A) → ℝ)
    (htau : ∀ n, Measurable (tau n))
    (hbefore : ∀ n history, history ∈ historyEvent n →
      (history ⟨n, by simp⟩).2 ≤ tau n history)
    (hcutoff : ∀ n,
      {path : ℕ → TimedState A | cutoff path = n} =
        {path : ℕ → TimedState A |
          Preorder.frestrictLe n path ∈ historyEvent n ∧
          tau n (Preorder.frestrictLe n path) < (path (n + 1)).2})
    (target : Set (TimedState A)) (htarget : MeasurableSet target) :
    let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
      hrateMeasurable happly hflow
    let mu := timedTrajectoryMeasureFrom rate reset flow Lambda hLambda hrate
      hbound hrateMeasurable happly hflow initial
    mu {path | path (cutoff path + 1) ∈ target} =
      ∑' n : ℕ, ∫⁻ history in historyEvent n,
        K (timedFlow flow (history ⟨n, by simp⟩)
            (tau n history - (history ⟨n, by simp⟩).2)) target *
          K (history ⟨n, by simp⟩) {next | tau n history < next.2}
        ∂(mu.map (Preorder.frestrictLe n)) := by
  dsimp only
  let K := timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow
    Lambda hLambda hrate hbound hrateMeasurable happly hflow
  let mu := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  let atom : ℕ → Set (ℕ → TimedState A) := fun n =>
    {path | cutoff path = n} ∩ {path | path (n + 1) ∈ target}
  have hatomMeasurable (n : ℕ) : MeasurableSet (atom n) := by
    rw [show atom n =
        {path : ℕ → TimedState A |
          Preorder.frestrictLe n path ∈ historyEvent n ∧
          tau n (Preorder.frestrictLe n path) < (path (n + 1)).2} ∩
          {path : ℕ → TimedState A | path (n + 1) ∈ target} by
      rw [← hcutoff n]]
    exact (((hhistory n).preimage (by fun_prop)).inter
      (measurableSet_lt ((htau n).comp (by fun_prop))
        ((measurable_snd.comp (measurable_pi_apply (n + 1)))))).inter
          (htarget.preimage (measurable_pi_apply (n + 1)))
  have hatomDisjoint : Pairwise (fun i j => Disjoint (atom i) (atom j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro path hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hunion :
      {path : ℕ → TimedState A | path (cutoff path + 1) ∈ target} =
        ⋃ n, atom n := by
    ext path
    constructor
    · intro hpath
      exact Set.mem_iUnion.2 ⟨cutoff path, rfl, hpath⟩
    · intro hpath
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hpath
      rcases hn with ⟨hncutoff, hntarget⟩
      change cutoff path = n at hncutoff
      change path (n + 1) ∈ target at hntarget
      simpa [hncutoff] using hntarget
  rw [hunion, measure_iUnion hatomDisjoint hatomMeasurable]
  apply tsum_congr
  intro n
  change mu (atom n) =
    ∫⁻ history in historyEvent n,
      K (timedFlow flow (history ⟨n, by simp⟩)
          (tau n history - (history ⟨n, by simp⟩).2)) target *
        K (history ⟨n, by simp⟩) {next | tau n history < next.2}
      ∂(mu.map (Preorder.frestrictLe n))
  rw [show atom n =
      {path : ℕ → TimedState A |
        Preorder.frestrictLe n path ∈ historyEvent n ∧
        tau n (Preorder.frestrictLe n path) < (path (n + 1)).2 ∧
        path (n + 1) ∈ target} by
    rw [show atom n =
        {path : ℕ → TimedState A | cutoff path = n} ∩
          {path : ℕ → TimedState A | path (n + 1) ∈ target} by rfl,
      hcutoff n]
    ext path
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_assoc]]
  exact timedTrajectoryMeasureFrom_adaptedAtom_after_randomTime rate reset flow
    Lambda hLambda hrate hbound hrateMeasurable happly hflow hsemigroup
    initial n (historyEvent n) (hhistory n) (tau n) (htau n)
    (hbefore n) target htarget

end

end Renewal.GeneralFinitePDMP
