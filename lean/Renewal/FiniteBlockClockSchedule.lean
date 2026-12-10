import Renewal.FiniteBlockProposalTimed

/-!
# Concrete clock schedule for the finite-block success event

The independent exponential waiting-time witness is converted into an
explicit graphical schedule.  In cover interval `i`, the schedule waits for
the sampled baseline ring, performs the prescribed common reset, and flows
to the end of the interval.  On the successful event every segment is
nonnegative, the aggregate residual clock lies beyond the cover horizon,
and the resulting schedule coalesces every initial ordered pair.
-/

namespace Renewal.FiniteBlockCoalescence

noncomputable section

open MeasureTheory ProbabilityTheory
open MeasurableDobrushin

/-- Timestamped graphical schedule carried by the independent first-ring
samples of the cover intervals.  The clamp makes the definition total; it
is invisible almost surely under the exponential law. -/
def baselineCoverClockSchedule
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ) :
    List (FinitePDMP.AttractiveOperation V) :=
  (List.ofFn fun i =>
    [.flow (max (wait i) 0),
      .commonReset (cover i),
      .flow (delta - max (wait i) 0)]).flatten

/-- Physical duration contributed by one graphical operation. -/
def graphicalOperationDuration
    {V : Type*} : FinitePDMP.AttractiveOperation V → ℝ
  | .flow gap => gap
  | .commonReset _ => 0
  | .lowerReset _ => 0

/-- Total physical duration of a finite graphical schedule. -/
def graphicalScheduleDuration
    {V : Type*} (operations : List (FinitePDMP.AttractiveOperation V)) : ℝ :=
  (operations.map graphicalOperationDuration).sum

theorem baselineCoverClockSchedule_duration
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ) :
    graphicalScheduleDuration
        (baselineCoverClockSchedule delta cover wait) =
      (coverSize : ℝ) * delta := by
  simp [graphicalScheduleDuration, baselineCoverClockSchedule,
    graphicalOperationDuration, List.sum_flatten, List.sum_ofFn]

/-- Apply a finite list of state updates depending on a common parameter. -/
def parameterizedListFold
    {Ω S I : Type*} (step : Ω → I → S → S)
    (labels : List I) (parameter : Ω) (initial : S) : S :=
  labels.foldl (fun state label => step parameter label state) initial

theorem measurable_parameterizedListFold
    {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (step : Ω → I → S → S)
    (hstep : ∀ label,
      Measurable (fun pair : Ω × S => step pair.1 label pair.2))
    (labels : List I) :
    Measurable (fun pair : Ω × S =>
      parameterizedListFold step labels pair.1 pair.2) := by
  induction labels with
  | nil =>
      simpa [parameterizedListFold] using
        (measurable_snd : Measurable (Prod.snd : Ω × S → S))
  | cons label labels ih =>
      simp only [parameterizedListFold, List.foldl_cons]
      exact ih.comp (measurable_fst.prodMk (hstep label))

/-- One restarted cover interval: wait for the selected baseline ring,
reset its edge in both copies, then flow to the interval endpoint. -/
def baselineClockIntervalUpdate
    {V : Type*} [DecidableEq V]
    (delta : ℝ) (edge : Hyperedge V) (wait : ℝ)
    (pair : (V → ℝ) × (V → ℝ)) :
    (V → ℝ) × (V → ℝ) :=
  FinitePDMP.applyAttractiveSchedule
    [.flow (max wait 0), .commonReset edge,
      .flow (delta - max wait 0)] pair

theorem measurable_baselineClockIntervalUpdate
    {V : Type*} [Fintype V] [DecidableEq V]
    (delta : ℝ) (edge : Hyperedge V) :
    Measurable (fun pair : ℝ × ((V → ℝ) × (V → ℝ)) =>
      baselineClockIntervalUpdate delta edge pair.1 pair.2) := by
  unfold baselineClockIntervalUpdate FinitePDMP.applyAttractiveSchedule
    FinitePDMP.applyAttractiveOperation
  simp only [List.foldl_cons, List.foldl_nil]
  have hgap : Measurable (fun pair :
      ℝ × ((V → ℝ) × (V → ℝ)) => max pair.1 0) :=
    measurable_fst.max measurable_const
  have hlowerFlow : Measurable (fun pair :
      ℝ × ((V → ℝ) × (V → ℝ)) =>
        FinitePDMP.ageFlow pair.2.1 (max pair.1 0)) :=
    FinitePDMP.measurable_ageFlow.comp
      ((measurable_fst.comp measurable_snd).prodMk hgap)
  have hupperFlow : Measurable (fun pair :
      ℝ × ((V → ℝ) × (V → ℝ)) =>
        FinitePDMP.ageFlow pair.2.2 (max pair.1 0)) :=
    FinitePDMP.measurable_ageFlow.comp
      ((measurable_snd.comp measurable_snd).prodMk hgap)
  have hlowerReset := (FinitePDMP.measurable_resetEdge edge).comp hlowerFlow
  have hupperReset := (FinitePDMP.measurable_resetEdge edge).comp hupperFlow
  have hremaining : Measurable (fun pair :
      ℝ × ((V → ℝ) × (V → ℝ)) => delta - max pair.1 0) :=
    measurable_const.sub hgap
  exact
    (FinitePDMP.measurable_ageFlow.comp
      (hlowerReset.prodMk hremaining)).prodMk
    (FinitePDMP.measurable_ageFlow.comp
      (hupperReset.prodMk hremaining))

/-- Measurable output obtained by composing the restarted cover intervals
in their prescribed order. -/
def baselineCoverClockOutput
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ)
    (initial : (V → ℝ) × (V → ℝ)) :
    (V → ℝ) × (V → ℝ) :=
  parameterizedListFold
    (fun wait i pair =>
      baselineClockIntervalUpdate delta (cover i) (wait i) pair)
    (List.ofFn fun i : Fin coverSize => i) wait initial

theorem measurable_baselineCoverClockOutput
    {V : Type*} [Fintype V] [DecidableEq V] {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V) :
    Measurable (fun pair :
      (Fin coverSize → ℝ) × ((V → ℝ) × (V → ℝ)) =>
        baselineCoverClockOutput delta cover pair.1 pair.2) := by
  apply measurable_parameterizedListFold
  intro i
  have hinput : Measurable (fun pair :
      (Fin coverSize → ℝ) × ((V → ℝ) × (V → ℝ)) =>
        (pair.1 i, pair.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (measurable_baselineClockIntervalUpdate delta (cover i)).comp hinput

theorem foldl_flatten_eq_foldl
    {α S : Type*} (f : S → α → S)
    (lists : List (List α)) (initial : S) :
    lists.flatten.foldl f initial =
      lists.foldl (fun state operations => operations.foldl f state)
        initial := by
  induction lists generalizing initial with
  | nil => rfl
  | cons operations lists ih =>
      simp only [List.flatten_cons, List.foldl_append, List.foldl_cons]
      exact ih _

theorem baselineCoverClockOutput_eq_schedule
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ)
    (initial : (V → ℝ) × (V → ℝ)) :
    baselineCoverClockOutput delta cover wait initial =
      FinitePDMP.applyAttractiveSchedule
        (baselineCoverClockSchedule delta cover wait) initial := by
  unfold baselineCoverClockOutput parameterizedListFold
    baselineClockIntervalUpdate baselineCoverClockSchedule
    FinitePDMP.applyAttractiveSchedule
  rw [foldl_flatten_eq_foldl]
  rw [List.ofFn_comp'
    (fun i : Fin coverSize => i)
    (fun i =>
      [FinitePDMP.AttractiveOperation.flow (max (wait i) 0),
        .commonReset (cover i),
        .flow (delta - max (wait i) 0)])]
  simp only [List.foldl_map]

theorem commonReset_mem_baselineCoverClockSchedule
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ) (i : Fin coverSize) :
    .commonReset (cover i) ∈
      baselineCoverClockSchedule delta cover wait := by
  unfold baselineCoverClockSchedule
  rw [List.mem_flatten]
  refine ⟨[.flow (max (wait i) 0), .commonReset (cover i),
    .flow (delta - max (wait i) 0)], ?_, by simp⟩
  rw [List.mem_ofFn]
  exact ⟨i, rfl⟩

theorem baselineCoverClockSchedule_hasNoLower
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ) :
    HasNoLowerReset (baselineCoverClockSchedule delta cover wait) := by
  intro edge hedge
  unfold baselineCoverClockSchedule at hedge
  rw [List.mem_flatten] at hedge
  obtain ⟨operations, hoperations, hedge⟩ := hedge
  rw [List.mem_ofFn] at hoperations
  obtain ⟨i, rfl⟩ := hoperations
  simp at hedge

theorem baselineCoverClockSchedule_vertices_eq_univ
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (wait : Fin coverSize → ℝ) :
    commonResetVertices (baselineCoverClockSchedule delta cover wait) =
      Set.univ := by
  ext u
  constructor
  · exact fun _ => Set.mem_univ u
  · intro _
    obtain ⟨i, hui⟩ := hcover u
    rw [mem_commonResetVertices_iff]
    exact ⟨cover i,
      commonReset_mem_baselineCoverClockSchedule delta cover wait i, hui⟩

/-- Arbitrary additional flows and common resets do not spoil the cover
event: every no-lower schedule containing the prescribed common resets
coalesces.  This is the insertion-robust form used for the full
chronological proposal process. -/
theorem applyAttractiveSchedule_coalesces_of_cover_mem
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (operations : List (FinitePDMP.AttractiveOperation V))
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (hnoLower : HasNoLowerReset operations)
    (hmem : ∀ i, .commonReset (cover i) ∈ operations)
    (pair : (V → ℝ) × (V → ℝ)) :
    (FinitePDMP.applyAttractiveSchedule operations pair).1 =
      (FinitePDMP.applyAttractiveSchedule operations pair).2 := by
  apply applyAttractiveSchedule_coalesces_of_commonReset_cover operations
    pair hnoLower
  ext u
  constructor
  · exact fun _ => Set.mem_univ u
  · intro _
    obtain ⟨i, hui⟩ := hcover u
    rw [mem_commonResetVertices_iff]
    exact ⟨cover i, hmem i, hui⟩

theorem baselineCoverClockSchedule_all_valid
    {V : Type*} {coverSize : ℕ}
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (cover : Fin coverSize → Hyperedge V)
    (wait : Fin coverSize → ℝ)
    (hwait : ∀ i, wait i ≤ delta) :
    ∀ operation ∈ baselineCoverClockSchedule delta cover wait,
      operation.Valid := by
  intro operation hoperation
  unfold baselineCoverClockSchedule at hoperation
  rw [List.mem_flatten] at hoperation
  obtain ⟨operations, hoperations, hoperation⟩ := hoperation
  rw [List.mem_ofFn] at hoperations
  obtain ⟨i, rfl⟩ := hoperations
  simp only [List.mem_cons] at hoperation
  rcases hoperation with rfl | rfl | hoperation
  · exact le_max_right _ _
  · trivial
  · rcases hoperation with rfl | hnil
    · exact sub_nonneg.mpr (max_le (hwait i) hdelta)
    · simp at hnil

/-- Membership in the independent exponential success event gives all
interval bounds and excludes the residual proposal clock through `T`. -/
theorem successfulClockEvent_schedule_spec
    {coverSize : ℕ} {delta T : ℝ}
    {sample : (Fin coverSize → ℝ) × ℝ}
    (hsample : sample ∈ successfulClockEvent delta T coverSize) :
    (∀ i, sample.1 i ≤ delta) ∧ T < sample.2 := by
  constructor
  · intro i
    exact hsample.1 i (Set.mem_univ i)
  · exact hsample.2

/-- The concrete timestamped cover schedule coalesces on the successful
independent-clock event, while its residual clock is absent up to `T`. -/
theorem successfulClockEvent_schedule_coalesces
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (delta T : ℝ) (hdelta : 0 ≤ delta)
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (sample : (Fin coverSize → ℝ) × ℝ)
    (hsample : sample ∈ successfulClockEvent delta T coverSize)
    (pair : (V → ℝ) × (V → ℝ)) :
    (∀ operation ∈
        baselineCoverClockSchedule delta cover sample.1,
          operation.Valid) ∧
      T < sample.2 ∧
      (FinitePDMP.applyAttractiveSchedule
        (baselineCoverClockSchedule delta cover sample.1) pair).1 =
      (FinitePDMP.applyAttractiveSchedule
        (baselineCoverClockSchedule delta cover sample.1) pair).2 := by
  have hspec := successfulClockEvent_schedule_spec hsample
  refine ⟨baselineCoverClockSchedule_all_valid delta hdelta cover sample.1
      hspec.1, hspec.2, ?_⟩
  exact applyAttractiveSchedule_coalesces_of_commonReset_cover
    (baselineCoverClockSchedule delta cover sample.1) pair
    (baselineCoverClockSchedule_hasNoLower delta cover sample.1)
    (baselineCoverClockSchedule_vertices_eq_univ delta cover hcover sample.1)

/-- Coupled terminal output carried by the independent clock witness. -/
def finiteBlockClockCoupledOutput
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (x y : V → ℝ)
    (sample : (Fin coverSize → ℝ) × ℝ) :
    (V → ℝ) × (V → ℝ) :=
  baselineCoverClockOutput delta cover sample.1 (x, y)

theorem measurable_finiteBlockClockCoupledOutput
    {V : Type*} [Fintype V] [DecidableEq V] {coverSize : ℕ}
    (delta : ℝ) (cover : Fin coverSize → Hyperedge V)
    (x y : V → ℝ) :
    Measurable (finiteBlockClockCoupledOutput delta cover x y) := by
  exact (measurable_baselineCoverClockOutput delta cover).comp
    (measurable_fst.prodMk measurable_const)

theorem finiteBlockClockCoupledOutput_mem_diagonal_of_success
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (delta T : ℝ) (hdelta : 0 ≤ delta)
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (x y : V → ℝ)
    (sample : (Fin coverSize → ℝ) × ℝ)
    (hsample : sample ∈ successfulClockEvent delta T coverSize) :
    finiteBlockClockCoupledOutput delta cover x y sample ∈
      Set.diagonal (V → ℝ) := by
  rw [Set.mem_diagonal_iff]
  unfold finiteBlockClockCoupledOutput
  rw [baselineCoverClockOutput_eq_schedule]
  exact (successfulClockEvent_schedule_coalesces delta T hdelta cover hcover
    sample hsample (x, y)).2.2

/-- All finite-block minorization obligations reduce to one explicit
marginal-law identity: if the concrete clock output has the desired two
time-`T` marginals, the exact manuscript coalescence certificate follows. -/
noncomputable def finiteBlockUniformCoalescenceCertificate_of_clockMarginals
    {V : Type*} [Fintype V] [DecidableEq V] {coverSize : ℕ}
    (K : Kernel (V → ℝ) (V → ℝ))
    (edgeCount qMinus qPlus delta : ℝ)
    (hedgeCount : 0 < edgeCount)
    (hqMinus : 0 < qMinus) (hqOrder : qMinus < qPlus)
    (hdelta : 0 < delta)
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (hdiagonal : MeasurableSet (Set.diagonal (V → ℝ)))
    (hmarginals : ∀ x y,
      IsProbabilityCoupling (K x) (K y)
        ((successfulClockLaw qMinus (edgeCount * (qPlus - qMinus))
          coverSize).map
            (finiteBlockClockCoupledOutput delta cover x y))) :
    UniformCoalescenceCertificate K
      (minorizationConstant edgeCount qMinus qPlus delta coverSize) := by
  let residualRate := edgeCount * (qPlus - qMinus)
  let T := (coverSize : ℝ) * delta
  have hresidual : 0 < residualRate :=
    mul_pos hedgeCount (sub_pos.mpr hqOrder)
  letI : IsProbabilityMeasure (expMeasure qMinus) :=
    isProbabilityMeasure_expMeasure hqMinus
  letI : IsProbabilityMeasure (baselineCoverClockLaw qMinus coverSize) := by
    unfold baselineCoverClockLaw
    infer_instance
  letI : IsProbabilityMeasure (expMeasure residualRate) :=
    isProbabilityMeasure_expMeasure hresidual
  letI : IsProbabilityMeasure
      (successfulClockLaw qMinus residualRate coverSize) := by
    unfold successfulClockLaw
    infer_instance
  apply uniformCoalescenceCertificateOfSuccessEvent
    (successfulClockLaw qMinus residualRate coverSize) K
    (minorizationConstant edgeCount qMinus qPlus delta coverSize)
    (fun x y => finiteBlockClockCoupledOutput delta cover x y)
    (fun x y => measurable_finiteBlockClockCoupledOutput delta cover x y)
    (successfulClockEvent delta T coverSize) hdiagonal
  · rw [successfulClockEvent_real_eq_minorizationConstant edgeCount qMinus
      qPlus delta coverSize hedgeCount hqMinus hqOrder hdelta]
  · intro x y
    exact hmarginals x y
  · intro x y sample hsample
    exact finiteBlockClockCoupledOutput_mem_diagonal_of_success delta T
      hdelta.le cover hcover x y sample hsample

/-- Exact finite-block clock witness: the successful event has precisely the
boxed manuscript probability, that probability is positive, and every
sample in the event produces a valid coalescing schedule with no residual
proposal before the cover horizon. -/
theorem finiteBlockClockWitness_exact
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (edgeCount qMinus qPlus delta : ℝ)
    (hedgeCount : 0 < edgeCount)
    (hqMinus : 0 < qMinus) (hqOrder : qMinus < qPlus)
    (hdelta : 0 < delta)
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i) :
    let residualRate := edgeCount * (qPlus - qMinus)
    let T := (coverSize : ℝ) * delta
    (successfulClockLaw qMinus residualRate coverSize).real
        (successfulClockEvent delta T coverSize) =
          minorizationConstant edgeCount qMinus qPlus delta coverSize ∧
      0 < minorizationConstant edgeCount qMinus qPlus delta coverSize ∧
      ∀ sample ∈ successfulClockEvent delta T coverSize,
        ∀ pair : (V → ℝ) × (V → ℝ),
          (∀ operation ∈
              baselineCoverClockSchedule delta cover sample.1,
                operation.Valid) ∧
            T < sample.2 ∧
            (FinitePDMP.applyAttractiveSchedule
              (baselineCoverClockSchedule delta cover sample.1) pair).1 =
            (FinitePDMP.applyAttractiveSchedule
              (baselineCoverClockSchedule delta cover sample.1) pair).2 := by
  dsimp only
  refine ⟨successfulClockEvent_real_eq_minorizationConstant edgeCount qMinus
      qPlus delta coverSize hedgeCount hqMinus hqOrder hdelta,
    minorizationConstant_pos edgeCount qMinus qPlus delta coverSize hqMinus
      hdelta, ?_⟩
  intro sample hsample pair
  exact successfulClockEvent_schedule_coalesces delta
    ((coverSize : ℝ) * delta) hdelta.le cover hcover sample hsample pair

end

end Renewal.FiniteBlockCoalescence
