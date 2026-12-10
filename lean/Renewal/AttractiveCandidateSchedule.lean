import Renewal.StateDependentThinning
import Renewal.FiniteBlockCoalescence

/-!
# Candidate-mark schedules and finite-block coalescence

The state-dependent thinning kernel produces three-valued marks.  This file
connects lists of those marks to the deterministic attractive schedules and
to the finite-block coalescence theorem.
-/

namespace Renewal.FinitePDMP

/-- A finite cover with one sampled thinning mark attached to every
prescribed edge. -/
def markedCoverSchedule
    {V : Type*} {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark) :
    List (AttractiveOperation V) :=
  List.ofFn fun i => (marks i).operation (cover i)

theorem markedCoverSchedule_all_valid
    {V : Type*} {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark) :
    ∀ operation ∈ markedCoverSchedule cover marks, operation.Valid := by
  intro operation hoperation
  rw [markedCoverSchedule, List.mem_ofFn] at hoperation
  obtain ⟨i, rfl⟩ := hoperation
  exact attractiveCandidateMark_operation_valid (cover i) (marks i)

theorem markedCoverSchedule_preserves_order
    {V : Type*} [DecidableEq V] {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark)
    (pair : (V → ℝ) × (V → ℝ))
    (hpair : OrderedNonnegativePair pair) :
    OrderedNonnegativePair
      (applyAttractiveSchedule (markedCoverSchedule cover marks) pair) :=
  applyAttractiveSchedule_preserves_order
    (markedCoverSchedule cover marks)
    (markedCoverSchedule_all_valid cover marks) pair hpair

theorem markedCoverSchedule_eq_commonResetCoverSchedule
    {V : Type*} {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark)
    (hcommon : ∀ i, marks i = .common) :
    markedCoverSchedule cover marks =
      FiniteBlockCoalescence.commonResetCoverSchedule cover := by
  have hmarks : marks = fun _ => .common := funext hcommon
  subst marks
  rfl

/-- If every prescribed candidate realizes its common mark, the marked
schedule coalesces on every vertex covered by the chosen edges. -/
theorem markedCoverSchedule_coalesces_of_all_common
    {V : Type*} [DecidableEq V] {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (marks : Fin n → AttractiveCandidateMark)
    (hcommon : ∀ i, marks i = .common)
    (pair : (V → ℝ) × (V → ℝ)) :
    (applyAttractiveSchedule (markedCoverSchedule cover marks) pair).1 =
      (applyAttractiveSchedule (markedCoverSchedule cover marks) pair).2 := by
  rw [markedCoverSchedule_eq_commonResetCoverSchedule cover marks hcommon]
  exact FiniteBlockCoalescence.commonResetCoverSchedule_coalesces
    cover hcover pair

/-- A thinning mark is lower-only exactly when its associated graphical
operation is an unmatched lower reset. -/
theorem operation_eq_lowerReset_iff
    {V : Type*} (edge edge' : Hyperedge V)
    (mark : AttractiveCandidateMark) :
    mark.operation edge = .lowerReset edge' ↔
      mark = .lowerOnly ∧ edge = edge' := by
  cases mark <;> simp [AttractiveCandidateMark.operation]

theorem markedCoverSchedule_hasNoLower
    {V : Type*} {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark)
    (hnoLower : ∀ i, marks i ≠ .lowerOnly) :
    FiniteBlockCoalescence.HasNoLowerReset
      (markedCoverSchedule cover marks) := by
  intro edge hedge
  rw [markedCoverSchedule, List.mem_ofFn] at hedge
  obtain ⟨i, hi⟩ := hedge
  have := (operation_eq_lowerReset_iff (cover i) edge (marks i)).1 hi
  exact hnoLower i this.1

theorem mem_commonResetVertices_markedCoverSchedule
    {V : Type*} {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark)
    {u : V}
    (hu : ∃ i, marks i = .common ∧ u ∈ cover i) :
    u ∈ FiniteBlockCoalescence.commonResetVertices
      (markedCoverSchedule cover marks) := by
  rw [FiniteBlockCoalescence.mem_commonResetVertices_iff]
  obtain ⟨i, hi, hui⟩ := hu
  refine ⟨cover i, ?_, hui⟩
  rw [markedCoverSchedule, List.mem_ofFn]
  exact ⟨i, by simp [hi, AttractiveCandidateMark.operation]⟩

/-- The precise deterministic successful-event interface: no lower-only
mark occurs and the common marks cover the observed block. -/
theorem markedCoverSchedule_coalesces_of_common_cover
    {V : Type*} [DecidableEq V] {n : ℕ}
    (cover : Fin n → Hyperedge V)
    (marks : Fin n → AttractiveCandidateMark)
    (hnoLower : ∀ i, marks i ≠ .lowerOnly)
    (hcover : ∀ u : V, ∃ i, marks i = .common ∧ u ∈ cover i)
    (pair : (V → ℝ) × (V → ℝ)) :
    (applyAttractiveSchedule (markedCoverSchedule cover marks) pair).1 =
      (applyAttractiveSchedule (markedCoverSchedule cover marks) pair).2 := by
  apply FiniteBlockCoalescence.applyAttractiveSchedule_coalesces_of_commonReset_cover
  · exact markedCoverSchedule_hasNoLower cover marks hnoLower
  · apply Set.eq_univ_of_forall
    intro u
    exact mem_commonResetVertices_markedCoverSchedule cover marks (hcover u)

/-- A uniform positive lower bound on the upper/common edge rate gives the
corresponding lower bound on the one-candidate common-mark mass. -/
theorem attractiveCandidatePMF_common_lower_bound
    {rLower rUpper Λ qMinus : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ)
    (hq : qMinus ≤ rUpper) :
    ENNReal.ofReal (qMinus / Λ) ≤
      attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound
        .common := by
  rw [attractiveCandidatePMF_upper_accept]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hq hΛ.le)

end Renewal.FinitePDMP
