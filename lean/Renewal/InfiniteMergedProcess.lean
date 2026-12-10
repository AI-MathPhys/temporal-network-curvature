import Renewal.InfiniteAttractiveSchedule

/-!
# Chronological merging of countable graphical clocks

When the set of candidates in a bounded time window is finite and candidate
times have no ties, this module turns the set-valued graphical construction
into its unique chronological list.  This is the deterministic merge needed
before defining the infinite-volume process on successive finite horizons.
-/

open Set

namespace Renewal.FinitePDMP

variable {E : Type*}

/-- Physical timestamp of an edge/candidate label. -/
def candidateLabelTime (clock : E → ℕ → ℝ) (label : E × ℕ) : ℝ :=
  candidateTime (clock label.1) label.2

/-- The finite chronological merge on `[0,T]`.  Stable insertion sorting
allows simultaneous candidates; their deterministic tie order is immaterial
for the existence of the finite merged schedule. -/
noncomputable def chronologicalCandidateList
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    List (E × ℕ) :=
  hfinite.toFinset.toList.insertionSort
    (fun left right =>
      candidateLabelTime clock left ≤ candidateLabelTime clock right)

theorem chronologicalCandidateList_nodup
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    (chronologicalCandidateList clock T hfinite).Nodup := by
  unfold chronologicalCandidateList
  exact (List.Perm.nodup_iff
    (List.perm_insertionSort
      (fun left right : E × ℕ =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right)
      hfinite.toFinset.toList)).2 hfinite.toFinset.nodup_toList

theorem mem_chronologicalCandidateList
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite)
    (label : E × ℕ) :
    label ∈ chronologicalCandidateList clock T hfinite ↔
      label ∈ globalPositiveCandidatesUpTo clock T := by
  unfold chronologicalCandidateList
  rw [List.mem_insertionSort, Finset.mem_toList, Set.Finite.mem_toFinset]

theorem chronologicalCandidateList_pairwise_time
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    (chronologicalCandidateList clock T hfinite).Pairwise
      (fun left right =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right) := by
  unfold chronologicalCandidateList
  exact List.pairwise_insertionSort _ _

/-- Every label in the chronological merge is a genuine positive candidate
whose timestamp lies below the chosen horizon. -/
theorem chronologicalCandidateList_time_le
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite)
    {label : E × ℕ}
    (hlabel : label ∈ chronologicalCandidateList clock T hfinite) :
    label.2 ≠ 0 ∧ candidateLabelTime clock label ≤ T := by
  have hglobal :=
    (mem_chronologicalCandidateList clock T hfinite label).1 hlabel
  simp only [globalPositiveCandidatesUpTo, Set.mem_iUnion,
    Set.mem_image, positiveCandidateIndicesUpTo, Set.mem_setOf_eq] at hglobal
  rcases hglobal with ⟨edge, n, hn, hp⟩
  cases hp
  exact hn

/-- Set membership in a global finite-window candidate set has the expected
pointwise characterization. -/
theorem mem_globalPositiveCandidatesUpTo_iff
    (clock : E → ℕ → ℝ) (T : ℝ) (label : E × ℕ) :
    label ∈ globalPositiveCandidatesUpTo clock T ↔
      label.2 ≠ 0 ∧ candidateLabelTime clock label ≤ T := by
  constructor
  · intro hlabel
    simp only [globalPositiveCandidatesUpTo, Set.mem_iUnion,
      Set.mem_image, positiveCandidateIndicesUpTo, Set.mem_setOf_eq] at hlabel
    rcases hlabel with ⟨edge, n, hn, rfl⟩
    exact hn
  · rintro ⟨hn, htime⟩
    simp only [globalPositiveCandidatesUpTo, Set.mem_iUnion,
      Set.mem_image, positiveCandidateIndicesUpTo, Set.mem_setOf_eq]
    exact ⟨label.1, label.2, ⟨hn, htime⟩, by cases label; rfl⟩

theorem globalPositiveCandidatesUpTo_mono
    (clock : E → ℕ → ℝ) {S T : ℝ} (hST : S ≤ T) :
    globalPositiveCandidatesUpTo clock S ⊆
      globalPositiveCandidatesUpTo clock T := by
  intro label hlabel
  rw [mem_globalPositiveCandidatesUpTo_iff] at hlabel ⊢
  exact ⟨hlabel.1, hlabel.2.trans hST⟩

/-- Restricting a larger-horizon chronological list to labels already
visible by `S` gives exactly the list constructed directly at `S`.  The
no-tie hypothesis is the almost-sure clock property that makes chronological
order unique. -/
theorem chronologicalCandidateList_filter_horizon
    [DecidableEq E] (clock : E → ℕ → ℝ) {S T : ℝ} (hST : S ≤ T)
    (hfiniteS : (globalPositiveCandidatesUpTo clock S).Finite)
    (hfiniteT : (globalPositiveCandidatesUpTo clock T).Finite)
    (hnoTies : ∀ left ∈ globalPositiveCandidatesUpTo clock T,
      ∀ right ∈ globalPositiveCandidatesUpTo clock T,
        candidateLabelTime clock left = candidateLabelTime clock right →
          left = right) :
    (chronologicalCandidateList clock T hfiniteT).filter
        (fun label => candidateLabelTime clock label ≤ S) =
      chronologicalCandidateList clock S hfiniteS := by
  let large := chronologicalCandidateList clock T hfiniteT
  let small := chronologicalCandidateList clock S hfiniteS
  let restricted := large.filter
    (fun label => candidateLabelTime clock label ≤ S)
  have hlargePairwise :
      large.Pairwise (fun left right =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right) :=
    chronologicalCandidateList_pairwise_time clock T hfiniteT
  have hsmallPairwise :
      small.Pairwise (fun left right =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right) :=
    chronologicalCandidateList_pairwise_time clock S hfiniteS
  have hrestrictedPairwise :
      restricted.Pairwise (fun left right =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right) :=
    hlargePairwise.filter _
  have hrestrictedNodup : restricted.Nodup :=
    (chronologicalCandidateList_nodup clock T hfiniteT).filter _
  have hsmallNodup : small.Nodup :=
    chronologicalCandidateList_nodup clock S hfiniteS
  have hmem : ∀ label, label ∈ restricted ↔ label ∈ small := by
    intro label
    constructor
    · intro hlabel
      have hparts : label ∈ large ∧ candidateLabelTime clock label ≤ S := by
        simpa [restricted] using hlabel
      apply (mem_chronologicalCandidateList clock S hfiniteS label).2
      rw [mem_globalPositiveCandidatesUpTo_iff]
      have hglobalT :=
        (mem_chronologicalCandidateList clock T hfiniteT label).1 hparts.1
      rw [mem_globalPositiveCandidatesUpTo_iff] at hglobalT
      exact ⟨hglobalT.1, hparts.2⟩
    · intro hlabel
      have hglobalS :=
        (mem_chronologicalCandidateList clock S hfiniteS label).1 hlabel
      have hglobalT :=
        globalPositiveCandidatesUpTo_mono clock hST hglobalS
      have hlarge :
          label ∈ large :=
        (mem_chronologicalCandidateList clock T hfiniteT label).2 hglobalT
      have htime :
          candidateLabelTime clock label ≤ S :=
        (mem_globalPositiveCandidatesUpTo_iff clock S label).1 hglobalS |>.2
      simp [restricted, hlarge, htime]
  have hperm : restricted.Perm small :=
    (List.perm_ext_iff_of_nodup hrestrictedNodup hsmallNodup).2 hmem
  have hantisymm :
      ∀ left right, left ∈ restricted → right ∈ small →
        candidateLabelTime clock left ≤ candidateLabelTime clock right →
        candidateLabelTime clock right ≤ candidateLabelTime clock left →
        left = right := by
    intro left right hleft hright hlr hrl
    apply hnoTies left
    · have := (hmem left).1 hleft
      exact globalPositiveCandidatesUpTo_mono clock hST
        ((mem_chronologicalCandidateList clock S hfiniteS left).1 this)
    · exact globalPositiveCandidatesUpTo_mono clock hST
        ((mem_chronologicalCandidateList clock S hfiniteS right).1 hright)
    · exact le_antisymm hlr hrl
  exact List.Perm.eq_of_pairwise hantisymm hrestrictedPairwise
    hsmallPairwise hperm

/-- The chronological merge contains each finite-window candidate exactly
once, so its length is the cardinality of the candidate set. -/
theorem chronologicalCandidateList_length
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    (chronologicalCandidateList clock T hfinite).length =
      hfinite.toFinset.card := by
  unfold chronologicalCandidateList
  rw [List.length_insertionSort, Finset.length_toList]

/-- Insert deterministic aging flows between a chronological list of
graphical reset operations. -/
def timestampedAttractiveSchedule
    {V I : Type*} (time : I → ℝ)
    (operation : I → AttractiveOperation V) :
    ℝ → List I → List (AttractiveOperation V)
  | _, [] => []
  | previous, label :: labels =>
      .flow (time label - previous) :: operation label ::
        timestampedAttractiveSchedule time operation (time label) labels

/-- Timestamp reached after processing a list, with `previous` used for the
empty list. -/
def lastTimestamp {I : Type*} (time : I → ℝ) : ℝ → List I → ℝ
  | previous, [] => previous
  | _, label :: labels => lastTimestamp time (time label) labels

theorem lastTimestamp_le_of_all_le
    {I : Type*} (time : I → ℝ) (T previous : ℝ) (labels : List I)
    (hprevious : previous ≤ T)
    (hall : ∀ label ∈ labels, time label ≤ T) :
    lastTimestamp time previous labels ≤ T := by
  induction labels generalizing previous with
  | nil => exact hprevious
  | cons label labels ih =>
      simp only [lastTimestamp]
      exact ih (time label) (hall label (by simp)) fun next hnext =>
        hall next (by simp [hnext])

theorem timestampedAttractiveSchedule_all_valid
    {V I : Type*} (time : I → ℝ)
    (operation : I → AttractiveOperation V)
    (hop : ∀ label, (operation label).Valid)
    (previous : ℝ) (labels : List I)
    (hsorted : labels.Pairwise (fun left right => time left ≤ time right))
    (hstart : ∀ label ∈ labels, previous ≤ time label) :
    ∀ op ∈ timestampedAttractiveSchedule time operation previous labels,
      op.Valid := by
  induction labels generalizing previous with
  | nil =>
      simp [timestampedAttractiveSchedule]
  | cons label labels ih =>
      simp only [List.pairwise_cons] at hsorted
      have hgap : 0 ≤ time label - previous :=
        sub_nonneg.mpr (hstart label (by simp))
      have htailStart : ∀ next ∈ labels, time label ≤ time next :=
        hsorted.1
      intro op hmem
      simp only [timestampedAttractiveSchedule, List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact hgap
      · exact hop label
      · exact ih (time label) hsorted.2 htailStart op hmem

/-- Add the final deterministic flow from the last candidate to the
observation horizon. -/
def timestampedAttractiveScheduleThrough
    {V I : Type*} (time : I → ℝ)
    (operation : I → AttractiveOperation V)
    (start T : ℝ) (labels : List I) :
    List (AttractiveOperation V) :=
  timestampedAttractiveSchedule time operation start labels ++
    [.flow (T - lastTimestamp time start labels)]

theorem timestampedAttractiveScheduleThrough_all_valid
    {V I : Type*} (time : I → ℝ)
    (operation : I → AttractiveOperation V)
    (hop : ∀ label, (operation label).Valid)
    (start T : ℝ) (labels : List I)
    (hstartT : start ≤ T)
    (hsorted : labels.Pairwise (fun left right => time left ≤ time right))
    (hstart : ∀ label ∈ labels, start ≤ time label)
    (hT : ∀ label ∈ labels, time label ≤ T) :
    ∀ op ∈ timestampedAttractiveScheduleThrough time operation start T labels,
      op.Valid := by
  intro op hmem
  simp only [timestampedAttractiveScheduleThrough, List.mem_append,
    List.mem_singleton] at hmem
  rcases hmem with hmem | rfl
  · exact timestampedAttractiveSchedule_all_valid time operation hop start
      labels hsorted hstart op hmem
  · exact sub_nonneg.mpr
      (lastTimestamp_le_of_all_le time T start labels hstartT hT)

/-- Fixed-horizon state of the chronologically merged attractive graphical
construction. -/
noncomputable def mergedAttractiveStateAt
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    (V → ℝ) × (V → ℝ) :=
  applyAttractiveSchedule
    (timestampedAttractiveScheduleThrough (candidateLabelTime clock)
      operation 0 T
      (chronologicalCandidateList clock T hfinite))
    initial

/-- Read the state at an earlier observation time `S` from the candidate
list already constructed for a larger horizon `T`. -/
noncomputable def mergedAttractiveStateAtUsingHorizon
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (S T : ℝ)
    (hfiniteT : (globalPositiveCandidatesUpTo clock T).Finite) :
    (V → ℝ) × (V → ℝ) :=
  applyAttractiveSchedule
    (timestampedAttractiveScheduleThrough (candidateLabelTime clock)
      operation 0 S
      ((chronologicalCandidateList clock T hfiniteT).filter
        (fun label => candidateLabelTime clock label ≤ S)))
    initial

/-- Fixed-horizon merged states are projectively consistent: computing at
`S` directly or by restricting any larger no-tie finite candidate list gives
the same coupled configuration. -/
theorem mergedAttractiveStateAt_horizon_consistent
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) {S T : ℝ} (hST : S ≤ T)
    (hfiniteS : (globalPositiveCandidatesUpTo clock S).Finite)
    (hfiniteT : (globalPositiveCandidatesUpTo clock T).Finite)
    (hnoTies : ∀ left ∈ globalPositiveCandidatesUpTo clock T,
      ∀ right ∈ globalPositiveCandidatesUpTo clock T,
        candidateLabelTime clock left = candidateLabelTime clock right →
          left = right) :
    mergedAttractiveStateAtUsingHorizon clock operation initial S T hfiniteT =
      mergedAttractiveStateAt clock operation initial S hfiniteS := by
  unfold mergedAttractiveStateAtUsingHorizon mergedAttractiveStateAt
  rw [chronologicalCandidateList_filter_horizon clock hST hfiniteS hfiniteT
    hnoTies]

/-- The merged finite-window process preserves the graphical attractive
order pathwise. -/
theorem mergedAttractiveStateAt_preserves_order
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (hop : ∀ label, (operation label).Valid)
    (initial : (V → ℝ) × (V → ℝ)) (hinitial : OrderedNonnegativePair initial)
    (T : ℝ) (hTnonneg : 0 ≤ T)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite)
    (htimeNonneg : ∀ label ∈ globalPositiveCandidatesUpTo clock T,
      0 ≤ candidateLabelTime clock label) :
    OrderedNonnegativePair
      (mergedAttractiveStateAt clock operation initial T hfinite) := by
  let labels := chronologicalCandidateList clock T hfinite
  have hsorted : labels.Pairwise
      (fun left right =>
        candidateLabelTime clock left ≤ candidateLabelTime clock right) :=
    chronologicalCandidateList_pairwise_time clock T hfinite
  have hstart : ∀ label ∈ labels, 0 ≤ candidateLabelTime clock label := by
    intro label hlabel
    exact htimeNonneg label
      ((mem_chronologicalCandidateList clock T hfinite label).1 hlabel)
  have hthrough : ∀ label ∈ labels,
      candidateLabelTime clock label ≤ T := by
    intro label hlabel
    exact (chronologicalCandidateList_time_le clock T hfinite hlabel).2
  unfold mergedAttractiveStateAt
  exact applyAttractiveSchedule_preserves_order _ (by
    exact timestampedAttractiveScheduleThrough_all_valid
      (candidateLabelTime clock) operation hop 0 T labels hTnonneg
      hsorted hstart hthrough) initial hinitial

/-- Strictly increasing edge clocks make every genuine (positive-index)
candidate timestamp strictly positive. -/
theorem candidateLabelTime_pos_of_mem_global
    [DecidableEq E] (clock : E → ℕ → ℝ) (T : ℝ)
    (hregular : ∀ edge, StrictMono (candidateTime (clock edge)))
    {label : E × ℕ}
    (hlabel : label ∈ globalPositiveCandidatesUpTo clock T) :
    0 < candidateLabelTime clock label := by
  simp only [globalPositiveCandidatesUpTo, Set.mem_iUnion,
    Set.mem_image, positiveCandidateIndicesUpTo, Set.mem_setOf_eq] at hlabel
  rcases hlabel with ⟨edge, n, hn, rfl⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.1
  have hmono := hregular edge hnpos
  simpa [candidateLabelTime, candidateTime] using hmono

/-- Under the countable product clock law, every finite-horizon global
candidate set is tie-free almost surely.  This is stronger than choosing an
arbitrary stable ordering for simultaneous candidates: on the probability-one
event furnished here, chronological order is intrinsically unique. -/
theorem ae_infiniteEdgeClockLaw_globalPositiveCandidates_noTies
    [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (T : ℝ) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ left ∈ globalPositiveCandidatesUpTo clock T,
        ∀ right ∈ globalPositiveCandidatesUpTo clock T,
          candidateLabelTime clock left =
              candidateLabelTime clock right →
            left = right := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_positive_candidateTimes_pairwise_ne
      rate hrate] with clock hpairwise
  intro left hleft right hright htimes
  have hleftPositive :=
    (mem_globalPositiveCandidatesUpTo_iff clock T left).1 hleft |>.1
  have hrightPositive :=
    (mem_globalPositiveCandidatesUpTo_iff clock T right).1 hright |>.1
  by_contra hlabels
  exact hpairwise left right hleftPositive hrightPositive hlabels htimes

/-- A total pathwise version of the fixed-horizon merge.  On the null or
inadmissible set where global local finiteness fails it returns the initial
state; on every locally finite clock realization it is the chronological
construction above. -/
noncomputable def totalMergedAttractiveStateAt
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (T : ℝ) :
    (V → ℝ) × (V → ℝ) := by
  classical
  exact if hfinite : (globalPositiveCandidatesUpTo clock T).Finite then
      mergedAttractiveStateAt clock operation initial T hfinite
    else initial

theorem totalMergedAttractiveStateAt_eq
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    totalMergedAttractiveStateAt clock operation initial T =
      mergedAttractiveStateAt clock operation initial T hfinite := by
  classical
  simp only [totalMergedAttractiveStateAt, dif_pos hfinite]

/-- Totalized state at time `S` obtained by first constructing the
chronological schedule through the larger horizon `T`. -/
noncomputable def totalMergedAttractiveStateAtUsingHorizon
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (S T : ℝ) :
    (V → ℝ) × (V → ℝ) := by
  classical
  exact if hfinite : (globalPositiveCandidatesUpTo clock T).Finite then
      mergedAttractiveStateAtUsingHorizon clock operation initial S T hfinite
    else initial

theorem totalMergedAttractiveStateAtUsingHorizon_eq
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (S T : ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock T).Finite) :
    totalMergedAttractiveStateAtUsingHorizon
        clock operation initial S T =
      mergedAttractiveStateAtUsingHorizon
        clock operation initial S T hfinite := by
  classical
  simp only [totalMergedAttractiveStateAtUsingHorizon, dif_pos hfinite]

/-- Almost-sure projective consistency of the total chronological
construction: under summable positive edge rates, reading time `S` from any
larger finite horizon `T` gives exactly the state constructed directly at
`S`. -/
theorem ae_totalMergedAttractiveStateAt_horizon_consistent_of_summableRates
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ))
    (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      totalMergedAttractiveStateAtUsingHorizon
          clock (operation clock) initial S T =
        totalMergedAttractiveStateAt
          clock (operation clock) initial S := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
      rate hrate hrateSummable S hS,
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
      rate hrate hrateSummable T hT,
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_noTies
      rate hrate T] with clock hfiniteS hfiniteT hnoTies
  rw [totalMergedAttractiveStateAtUsingHorizon_eq
    clock (operation clock) initial S T hfiniteT]
  rw [totalMergedAttractiveStateAt_eq
    clock (operation clock) initial S hfiniteS]
  exact mergedAttractiveStateAt_horizon_consistent
    clock (operation clock) initial hST hfiniteS hfiniteT hnoTies

/-- A single probability-one event supports projective consistency
simultaneously at every pair of nonnegative real times.  Thus the totalized
fixed-horizon construction is not merely a collection of separately
almost-sure states: it is one coherent real-time graphical trajectory. -/
theorem ae_totalMergedAttractiveStateAt_horizon_consistent_all_times
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ S T : ℝ, 0 ≤ S → S ≤ T →
        totalMergedAttractiveStateAtUsingHorizon
            clock (operation clock) initial S T =
          totalMergedAttractiveStateAt
            clock (operation clock) initial S := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_all_horizons
      rate hrate hrateSummable,
    ae_infiniteEdgeClockLaw_positive_candidateTimes_pairwise_ne
      rate hrate] with clock hfinite hpairwise
  intro S T _hS hST
  have hfiniteS := hfinite S
  have hfiniteT := hfinite T
  have hnoTies :
      ∀ left ∈ globalPositiveCandidatesUpTo clock T,
        ∀ right ∈ globalPositiveCandidatesUpTo clock T,
          candidateLabelTime clock left =
              candidateLabelTime clock right →
            left = right := by
    intro left hleft right hright htimes
    have hleftPositive :=
      (mem_globalPositiveCandidatesUpTo_iff clock T left).1 hleft |>.1
    have hrightPositive :=
      (mem_globalPositiveCandidatesUpTo_iff clock T right).1 hright |>.1
    by_contra hlabels
    exact hpairwise left right hleftPositive hrightPositive hlabels htimes
  rw [totalMergedAttractiveStateAtUsingHorizon_eq
    clock (operation clock) initial S T hfiniteT]
  rw [totalMergedAttractiveStateAt_eq
    clock (operation clock) initial S hfiniteS]
  exact mergedAttractiveStateAt_horizon_consistent
    clock (operation clock) initial hST hfiniteS hfiniteT hnoTies

/-- Under summable edge rates, the chronologically merged fixed-horizon
graphical state exists almost surely and preserves the attractive order. -/
theorem ae_totalMergedAttractiveStateAt_preserves_order_of_summableRates
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (hop : ∀ clock label, (operation clock label).Valid)
    (initial : (V → ℝ) × (V → ℝ))
    (hinitial : OrderedNonnegativePair initial)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      OrderedNonnegativePair
        (totalMergedAttractiveStateAt clock (operation clock) initial T) := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
      rate hrate hrateSummable T hT,
    ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hfinite hregular
  rw [totalMergedAttractiveStateAt_eq clock (operation clock) initial T hfinite]
  exact mergedAttractiveStateAt_preserves_order clock (operation clock)
    (hop clock) initial hinitial T hT hfinite
    (fun label hlabel =>
      (candidateLabelTime_pos_of_mem_global clock T
        (fun edge => (hregular edge).1) hlabel).le)

/-- The total chronological construction viewed as one real-time graphical
path.  The definition is total on every clock realization; all substantive
properties below hold on the probability-one regular, locally finite clock
event. -/
noncomputable def totalMergedAttractivePath
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ))
    (clock : E → ℕ → ℝ) : ℝ → (V → ℝ) × (V → ℝ) :=
  fun T =>
    totalMergedAttractiveStateAt clock (operation clock) initial T

/-- The packaged path is projectively coherent on a single probability-one
event: reading time `S` by restricting any larger chronological horizon is
the same as evaluating the path directly at `S`. -/
theorem ae_totalMergedAttractivePath_horizon_consistent
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ S T : ℝ, 0 ≤ S → S ≤ T →
        totalMergedAttractiveStateAtUsingHorizon
            clock (operation clock) initial S T =
          totalMergedAttractivePath operation initial clock S := by
  simpa [totalMergedAttractivePath] using
    ae_totalMergedAttractiveStateAt_horizon_consistent_all_times
      rate hrate hrateSummable operation initial

/-- Under summable positive rates, attractive order holds simultaneously at
every nonnegative physical time along the packaged graphical path.  This is
an all-time statement on one probability-one event, rather than a separate
null-set statement for each deterministic time. -/
theorem ae_totalMergedAttractivePath_preserves_order_all_times
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (hop : ∀ clock label, (operation clock label).Valid)
    (initial : (V → ℝ) × (V → ℝ))
    (hinitial : OrderedNonnegativePair initial) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ T : ℝ, 0 ≤ T →
        OrderedNonnegativePair
          (totalMergedAttractivePath operation initial clock T) := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_all_horizons
      rate hrate hrateSummable,
    ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hfinite hregular
  intro T hT
  rw [totalMergedAttractivePath,
    totalMergedAttractiveStateAt_eq
      clock (operation clock) initial T (hfinite T)]
  exact mergedAttractiveStateAt_preserves_order clock (operation clock)
    (hop clock) initial hinitial T hT (hfinite T)
    (fun label hlabel =>
      (candidateLabelTime_pos_of_mem_global clock T
        (fun edge => (hregular edge).1) hlabel).le)

/-- If every genuine candidate timestamp is positive, the chronological
candidate list through time zero is empty. -/
theorem chronologicalCandidateList_zero_eq_nil_of_pos
    [DecidableEq E] (clock : E → ℕ → ℝ)
    (hfinite : (globalPositiveCandidatesUpTo clock 0).Finite)
    (hpositive : ∀ label ∈ globalPositiveCandidatesUpTo clock 0,
      0 < candidateLabelTime clock label) :
    chronologicalCandidateList clock 0 hfinite = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro label hlabel
  have hglobal :=
    (mem_chronologicalCandidateList clock 0 hfinite label).1 hlabel
  have htime :=
    (mem_globalPositiveCandidatesUpTo_iff clock 0 label).1 hglobal |>.2
  exact (not_lt_of_ge htime) (hpositive label hglobal)

/-- A regular locally finite chronological construction starts exactly from
its supplied initial state at physical time zero. -/
theorem mergedAttractiveStateAt_zero
    {V : Type*} [DecidableEq V] [DecidableEq E]
    (clock : E → ℕ → ℝ) (operation : E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ))
    (hfinite : (globalPositiveCandidatesUpTo clock 0).Finite)
    (hpositive : ∀ label ∈ globalPositiveCandidatesUpTo clock 0,
      0 < candidateLabelTime clock label) :
    mergedAttractiveStateAt clock operation initial 0 hfinite = initial := by
  unfold mergedAttractiveStateAt
  rw [chronologicalCandidateList_zero_eq_nil_of_pos clock hfinite hpositive]
  simp [timestampedAttractiveScheduleThrough,
    timestampedAttractiveSchedule, lastTimestamp,
    applyAttractiveSchedule, applyAttractiveOperation]

/-- The packaged real-time path has the prescribed time-zero value almost
surely under the summable independent edge-clock law. -/
theorem ae_totalMergedAttractivePath_zero
    {V : Type*} [DecidableEq V] [DecidableEq E] [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate)
    (operation : (E → ℕ → ℝ) → E × ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      totalMergedAttractivePath operation initial clock 0 = initial := by
  filter_upwards [
    ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
      rate hrate hrateSummable 0 le_rfl,
    ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hfinite hregular
  rw [totalMergedAttractivePath,
    totalMergedAttractiveStateAt_eq
      clock (operation clock) initial 0 hfinite]
  exact mergedAttractiveStateAt_zero clock (operation clock) initial hfinite
    (fun label hlabel =>
      candidateLabelTime_pos_of_mem_global clock 0
        (fun edge => (hregular edge).1) hlabel)

end Renewal.FinitePDMP
