import Renewal.MeasurableDobrushin
import Renewal.InfiniteAttractiveSchedule
import Renewal.ExponentialCompensator

/-!
# Finite-block coalescence consequences

This module kernel-checks the exact minorization constant and all consequences
of the manuscript's explicit successful-coupling event.  The remaining
model-specific task is solely to construct that event for the concrete finite
renewal PDMP; no total-variation or invariant-law step remains implicit.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FiniteBlockCoalescence

open MeasurableDobrushin

noncomputable section

/-! ## Deterministic successful-coupling event -/

/-- Vertices touched by at least one common reset in a graphical schedule. -/
def commonResetVertices {V : Type*} :
    List (FinitePDMP.AttractiveOperation V) → Set V
  | [] => ∅
  | .flow _ :: operations => commonResetVertices operations
  | .commonReset edge :: operations =>
      (edge : Set V) ∪ commonResetVertices operations
  | .lowerReset _ :: operations => commonResetVertices operations

/-- The successful finite-block event contains no unmatched/lower-only
reset. -/
def HasNoLowerReset {V : Type*}
    (operations : List (FinitePDMP.AttractiveOperation V)) : Prop :=
  ∀ edge, .lowerReset edge ∉ operations

/-- The two coordinates of a coupled age pair agree on a prescribed vertex
set. -/
def PairCoordinatesAgreeOn {V : Type*} (vertices : Set V)
    (pair : (V → ℝ) × (V → ℝ)) : Prop :=
  ∀ u ∈ vertices, pair.1 u = pair.2 u

theorem mem_commonResetVertices_iff
    {V : Type*} {u : V}
    {operations : List (FinitePDMP.AttractiveOperation V)} :
    u ∈ commonResetVertices operations ↔
      ∃ edge : Hyperedge V,
        .commonReset edge ∈ operations ∧ u ∈ edge := by
  induction operations with
  | nil => simp [commonResetVertices]
  | cons operation operations ih =>
      cases operation <;> simp [commonResetVertices, ih]

theorem pairCoordinatesAgreeOn_mono
    {V : Type*} {vertices₁ vertices₂ : Set V}
    {pair : (V → ℝ) × (V → ℝ)}
    (hpair : PairCoordinatesAgreeOn vertices₂ pair)
    (hsub : vertices₁ ⊆ vertices₂) :
    PairCoordinatesAgreeOn vertices₁ pair :=
  fun u hu => hpair u (hsub hu)

/-- Flows and common resets preserve every coordinate agreement already
created. -/
theorem pairCoordinatesAgreeOn_apply_of_not_lower
    {V : Type*} [DecidableEq V]
    (vertices : Set V) (operation : FinitePDMP.AttractiveOperation V)
    (pair : (V → ℝ) × (V → ℝ))
    (hpair : PairCoordinatesAgreeOn vertices pair)
    (hnotLower : ∀ edge, operation ≠ .lowerReset edge) :
    PairCoordinatesAgreeOn vertices
      (FinitePDMP.applyAttractiveOperation operation pair) := by
  intro u hu
  cases operation with
  | flow gap =>
      simp only [FinitePDMP.applyAttractiveOperation, FinitePDMP.ageFlow]
      rw [hpair u hu]
  | commonReset edge =>
      by_cases hue : u ∈ edge
      · simp [FinitePDMP.applyAttractiveOperation,
          FinitePDMP.resetEdge, hue]
      · simpa [FinitePDMP.applyAttractiveOperation,
          FinitePDMP.resetEdge, hue] using hpair u hu
  | lowerReset edge =>
      exact (hnotLower edge rfl).elim

theorem pairCoordinatesAgreeOn_applySchedule_of_noLower
    {V : Type*} [DecidableEq V]
    (vertices : Set V)
    (operations : List (FinitePDMP.AttractiveOperation V))
    (pair : (V → ℝ) × (V → ℝ))
    (hpair : PairCoordinatesAgreeOn vertices pair)
    (hnoLower : HasNoLowerReset operations) :
    PairCoordinatesAgreeOn vertices
      (FinitePDMP.applyAttractiveSchedule operations pair) := by
  induction operations generalizing pair with
  | nil => simpa [FinitePDMP.applyAttractiveSchedule] using hpair
  | cons operation operations ih =>
      rw [FinitePDMP.applyAttractiveSchedule, List.foldl_cons]
      apply ih
      · apply pairCoordinatesAgreeOn_apply_of_not_lower
          vertices operation pair hpair
        intro edge heq
        exact hnoLower edge (by simp [heq])
      · intro edge hedge
        exact hnoLower edge (by simp [hedge])

/-- A common reset makes the two coupled coordinates equal on its entire
edge, regardless of the incoming states. -/
theorem pairCoordinatesAgreeOn_commonReset
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V)
    (pair : (V → ℝ) × (V → ℝ)) :
    PairCoordinatesAgreeOn (edge : Set V)
      (FinitePDMP.applyAttractiveOperation
        (.commonReset edge) pair) := by
  intro u hu
  change u ∈ edge at hu
  simp only [FinitePDMP.applyAttractiveOperation,
    FinitePDMP.resetEdge, if_pos hu]

/-- On a schedule containing no lower-only reset, every vertex touched by a
common reset has coalesced by the end of the schedule. -/
theorem applyAttractiveSchedule_agrees_on_commonResetVertices
    {V : Type*} [DecidableEq V]
    (operations : List (FinitePDMP.AttractiveOperation V))
    (pair : (V → ℝ) × (V → ℝ))
    (hnoLower : HasNoLowerReset operations) :
    PairCoordinatesAgreeOn (commonResetVertices operations)
      (FinitePDMP.applyAttractiveSchedule operations pair) := by
  induction operations generalizing pair with
  | nil =>
      simp [commonResetVertices, PairCoordinatesAgreeOn,
        FinitePDMP.applyAttractiveSchedule]
  | cons operation operations ih =>
      have htail : HasNoLowerReset operations := by
        intro edge hedge
        exact hnoLower edge (by simp [hedge])
      cases operation with
      | flow gap =>
          rw [FinitePDMP.applyAttractiveSchedule, List.foldl_cons]
          simpa [commonResetVertices] using
            ih (FinitePDMP.applyAttractiveOperation (.flow gap) pair) htail
      | commonReset edge =>
          rw [FinitePDMP.applyAttractiveSchedule, List.foldl_cons]
          have hedgeAgree :
              PairCoordinatesAgreeOn (edge : Set V)
                (FinitePDMP.applyAttractiveSchedule operations
                  (FinitePDMP.applyAttractiveOperation
                    (.commonReset edge) pair)) :=
            pairCoordinatesAgreeOn_applySchedule_of_noLower
              (edge : Set V) operations
              (FinitePDMP.applyAttractiveOperation
                (.commonReset edge) pair)
              (pairCoordinatesAgreeOn_commonReset edge pair) htail
          have htailAgree :=
            ih (FinitePDMP.applyAttractiveOperation
              (.commonReset edge) pair) htail
          intro u hu
          simp only [commonResetVertices, Set.mem_union] at hu
          exact hu.elim (hedgeAgree u) (htailAgree u)
      | lowerReset edge =>
          exact (hnoLower edge (by simp)).elim

/-- If the common-reset edges cover the finite block, the successful
graphical schedule coalesces the two copies exactly. -/
theorem applyAttractiveSchedule_coalesces_of_commonReset_cover
    {V : Type*} [DecidableEq V]
    (operations : List (FinitePDMP.AttractiveOperation V))
    (pair : (V → ℝ) × (V → ℝ))
    (hnoLower : HasNoLowerReset operations)
    (hcover : commonResetVertices operations = Set.univ) :
    (FinitePDMP.applyAttractiveSchedule operations pair).1 =
      (FinitePDMP.applyAttractiveSchedule operations pair).2 := by
  funext u
  exact
    (applyAttractiveSchedule_agrees_on_commonResetVertices
      operations pair hnoLower) u (hcover.symm ▸ Set.mem_univ u)

/-- The canonical list containing one common reset for each edge in a
prescribed finite cover. -/
def commonResetCoverSchedule
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V) :
    List (FinitePDMP.AttractiveOperation V) :=
  List.ofFn fun i => .commonReset (cover i)

theorem commonResetCoverSchedule_hasNoLower
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V) :
    HasNoLowerReset (commonResetCoverSchedule cover) := by
  intro edge hedge
  rw [commonResetCoverSchedule, List.mem_ofFn] at hedge
  obtain ⟨i, hi⟩ := hedge
  cases hi

theorem commonResetCoverSchedule_vertices_eq_univ
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i) :
    commonResetVertices (commonResetCoverSchedule cover) = Set.univ := by
  ext u
  constructor
  · exact fun _ => Set.mem_univ u
  · intro _
    obtain ⟨i, hui⟩ := hcover u
    rw [mem_commonResetVertices_iff]
    exact ⟨cover i, by
      rw [commonResetCoverSchedule, List.mem_ofFn]
      exact ⟨i, rfl⟩, hui⟩

/-- The prescribed edge-cover schedule coalesces arbitrary initial copies. -/
theorem commonResetCoverSchedule_coalesces
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (pair : (V → ℝ) × (V → ℝ)) :
    (FinitePDMP.applyAttractiveSchedule
      (commonResetCoverSchedule cover) pair).1 =
    (FinitePDMP.applyAttractiveSchedule
      (commonResetCoverSchedule cover) pair).2 :=
  applyAttractiveSchedule_coalesces_of_commonReset_cover
    (commonResetCoverSchedule cover) pair
    (commonResetCoverSchedule_hasNoLower cover)
    (commonResetCoverSchedule_vertices_eq_univ cover hcover)

/-- The manuscript's finite-block coalescence constant, with
`T = coverSize * delta`. -/
def minorizationConstant
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ) : ℝ :=
  Real.exp
      (-edgeCount * (qPlus - qMinus) * ((coverSize : ℝ) * delta)) *
    (1 - Real.exp (-(qMinus * delta))) ^ coverSize

theorem minorizationConstant_pos
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hqMinus : 0 < qMinus) (hdelta : 0 < delta) :
    0 < minorizationConstant
      edgeCount qMinus qPlus delta coverSize := by
  have hproduct : 0 < qMinus * delta := mul_pos hqMinus hdelta
  have hexp : Real.exp (-(qMinus * delta)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hproduct)
  exact mul_pos (Real.exp_pos _)
    (pow_pos (sub_pos.mpr hexp) coverSize)

theorem minorizationConstant_le_one
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hedgeCount : 0 ≤ edgeCount)
    (hqMinus : 0 ≤ qMinus) (hqOrder : qMinus ≤ qPlus)
    (hdelta : 0 ≤ delta) :
    minorizationConstant edgeCount qMinus qPlus delta coverSize ≤ 1 := by
  have hexponent :
      -edgeCount * (qPlus - qMinus) * ((coverSize : ℝ) * delta) ≤ 0 := by
    have hnonneg :
        0 ≤ edgeCount * (qPlus - qMinus) *
          ((coverSize : ℝ) * delta) := by positivity
    linarith
  have hexpLe :
      Real.exp
          (-edgeCount * (qPlus - qMinus) *
            ((coverSize : ℝ) * delta)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexponent
  have hbaseNonneg :
      0 ≤ 1 - Real.exp (-(qMinus * delta)) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hqMinus hdelta)
  have hbaseLe : 1 - Real.exp (-(qMinus * delta)) ≤ 1 := by
    linarith [Real.exp_pos (-(qMinus * delta))]
  have hpowNonneg :
      0 ≤ (1 - Real.exp (-(qMinus * delta))) ^ coverSize :=
    pow_nonneg hbaseNonneg _
  have hpowLe :
      (1 - Real.exp (-(qMinus * delta))) ^ coverSize ≤ 1 :=
    pow_le_one₀ hbaseNonneg hbaseLe
  exact mul_le_one₀ hexpLe hpowNonneg hpowLe

/-- A concrete coupling certificate for every pair of rows of a Markov
kernel.  Its only substantive field is the lower bound on diagonal mass. -/
structure UniformCoalescenceCertificate
    {State : Type*} [MeasurableSpace State]
    (K : Kernel State State) (p : ℝ) where
  coupling : State → State → Measure (State × State)
  probability :
    ∀ x y, IsProbabilityMeasure (coupling x y)
  marginals :
    ∀ x y, IsProbabilityCoupling (K x) (K y) (coupling x y)
  coalescence :
    ∀ x y, p ≤ (coupling x y).real (Set.diagonal State)

/-- A measurable successful event on any probability space transfers to
diagonal mass of the pushforward coupling. -/
theorem success_event_le_pushforward_diagonal
    {Ω State : Type*} [MeasurableSpace Ω] [MeasurableSpace State]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (output : Ω → State × State) (houtput : Measurable output)
    (success : Set Ω)
    (hdiagonal : MeasurableSet (Set.diagonal State))
    (hsuccess : ∀ ω ∈ success, output ω ∈ Set.diagonal State) :
    P.real success ≤
      (P.map output).real (Set.diagonal State) := by
  have hsubset : success ⊆ output ⁻¹' Set.diagonal State :=
    fun ω hω => hsuccess ω hω
  calc
    P.real success ≤ P.real (output ⁻¹' Set.diagonal State) :=
      measureReal_mono hsubset
    _ = (P.map output).real (Set.diagonal State) := by
      change ENNReal.toReal (P (output ⁻¹' Set.diagonal State)) =
        ENNReal.toReal ((P.map output) (Set.diagonal State))
      rw [Measure.map_apply houtput hdiagonal]

/-- Constructor turning a common graphical probability space, measurable
two-copy outputs, correct marginals, and a uniform successful event into a
rowwise coalescence certificate. -/
noncomputable def uniformCoalescenceCertificateOfSuccessEvent
    {Ω State : Type*} [MeasurableSpace Ω] [MeasurableSpace State]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel State State) (p : ℝ)
    (output : State → State → Ω → State × State)
    (houtput : ∀ x y, Measurable (output x y))
    (success : Set Ω)
    (hdiagonal : MeasurableSet (Set.diagonal State))
    (hprobability : p ≤ P.real success)
    (hmarginals : ∀ x y,
      IsProbabilityCoupling (K x) (K y) (P.map (output x y)))
    (hsuccess : ∀ x y ω, ω ∈ success →
      output x y ω ∈ Set.diagonal State) :
    UniformCoalescenceCertificate K p where
  coupling x y := P.map (output x y)
  probability x y := by
    exact Measure.isProbabilityMeasure_map (houtput x y).aemeasurable
  marginals x y := hmarginals x y
  coalescence x y :=
    hprobability.trans
      (success_event_le_pushforward_diagonal P
        (output x y) (houtput x y) success
        hdiagonal (hsuccess x y))

/-- A uniform successful-coupling event gives the rowwise Dobrushin bound
`1-p`. -/
theorem row_tv_le_one_sub
    {State : Type*} [MeasurableSpace State] [Nonempty State]
    (K : Kernel State State) [IsMarkovKernel K]
    (p : ℝ) (certificate : UniformCoalescenceCertificate K p)
    (hdiagonal : MeasurableSet (Set.diagonal State)) :
    ∀ x y, tv (K x) (K y) ≤ 1 - p := by
  intro x y
  letI : IsProbabilityMeasure (certificate.coupling x y) :=
    certificate.probability x y
  exact tv_le_one_sub_of_probabilityCoupling_coalescence
    (K x) (K y) (certificate.coupling x y)
    (certificate.marginals x y) hdiagonal p
    (certificate.coalescence x y)

/-- The exact manuscript minorization constant therefore implies uniqueness
of a finite-block invariant probability measure as soon as the explicit
coupling certificate has been constructed. -/
theorem invariant_probability_unique_of_minorization
    {State : Type*} [MeasurableSpace State] [Nonempty State]
    (K : Kernel State State) [IsMarkovKernel K]
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hedgeCount : 0 ≤ edgeCount)
    (hqMinus : 0 < qMinus) (hqOrder : qMinus ≤ qPlus)
    (hdelta : 0 < delta)
    (certificate : UniformCoalescenceCertificate K
      (minorizationConstant edgeCount qMinus qPlus delta coverSize))
    (hdiagonal : MeasurableSet (Set.diagonal State))
    (π ν : Measure State)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (hπ : K ∘ₘ π = π) (hν : K ∘ₘ ν = ν) :
    π = ν := by
  let p :=
    minorizationConstant edgeCount qMinus qPlus delta coverSize
  have hp : 0 < p :=
    minorizationConstant_pos edgeCount qMinus qPlus delta coverSize
      hqMinus hdelta
  have hpOne : p ≤ 1 :=
    minorizationConstant_le_one edgeCount qMinus qPlus delta coverSize
      hedgeCount hqMinus.le hqOrder hdelta.le
  apply invariant_probability_unique_of_row_contraction
    K π ν (1 - p)
  · linarith
  · linarith
  · exact row_tv_le_one_sub K p certificate hdiagonal
  · exact hπ
  · exact hν

/-- Geometric convergence at the block-skeleton times from the same
minorization certificate. -/
theorem iterate_to_invariant_of_minorization
    {State : Type*} [MeasurableSpace State] [Nonempty State]
    (K : Kernel State State) [IsMarkovKernel K]
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hedgeCount : 0 ≤ edgeCount)
    (hqMinus : 0 < qMinus) (hqOrder : qMinus ≤ qPlus)
    (hdelta : 0 < delta)
    (certificate : UniformCoalescenceCertificate K
      (minorizationConstant edgeCount qMinus qPlus delta coverSize))
    (hdiagonal : MeasurableSet (Set.diagonal State))
    (μ π : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : K ∘ₘ π = π) :
    ∀ n,
      tv (iterate μ K n) π ≤
        (1 - minorizationConstant
          edgeCount qMinus qPlus delta coverSize) ^ n * tv μ π := by
  let p :=
    minorizationConstant edgeCount qMinus qPlus delta coverSize
  have hp : 0 < p :=
    minorizationConstant_pos edgeCount qMinus qPlus delta coverSize
      hqMinus hdelta
  have hpOne : p ≤ 1 :=
    minorizationConstant_le_one edgeCount qMinus qPlus delta coverSize
      hedgeCount hqMinus.le hqOrder hdelta.le
  apply iterate_to_invariant_geometric K μ π (1 - p)
  · linarith
  · linarith
  · exact row_tv_le_one_sub K p certificate hdiagonal
  · exact hπ

/-! ## Exact probability of the prescribed baseline-clock cover event -/

/-- Independent first baseline waiting times for the edges in a prescribed
cover. -/
noncomputable def baselineCoverClockLaw
    (qMinus : ℝ) (coverSize : ℕ) : Measure (Fin coverSize → ℝ) :=
  Measure.pi fun _ : Fin coverSize => expMeasure qMinus

/-- Every prescribed cover edge rings within its assigned interval of length
`delta`.  By the exponential memoryless property the intervals may be
restarted independently. -/
def baselineCoverEvent (delta : ℝ) (coverSize : ℕ) :
    Set (Fin coverSize → ℝ) :=
  Set.pi Set.univ fun _ => Set.Iic delta

theorem baselineCoverEvent_real
    (qMinus delta : ℝ) (coverSize : ℕ)
    (hqMinus : 0 < qMinus) (hdelta : 0 ≤ delta) :
    (baselineCoverClockLaw qMinus coverSize).real
        (baselineCoverEvent delta coverSize) =
      (1 - Real.exp (-(qMinus * delta))) ^ coverSize := by
  letI : IsProbabilityMeasure (expMeasure qMinus) :=
    isProbabilityMeasure_expMeasure hqMinus
  unfold baselineCoverClockLaw baselineCoverEvent
  change ENNReal.toReal
      ((Measure.pi fun _ : Fin coverSize => expMeasure qMinus)
        (Set.pi Set.univ fun _ => Set.Iic delta)) = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  have hcoordinate :
      ∀ _ : Fin coverSize,
        ENNReal.toReal (expMeasure qMinus (Set.Iic delta)) =
          1 - Real.exp (-(qMinus * delta)) := by
    intro _
    change (expMeasure qMinus).real (Set.Iic delta) = _
    rw [← cdf_eq_real, cdf_expMeasure_eq hqMinus]
    simp only [hdelta, ↓reduceIte]
  calc
    (∏ i : Fin coverSize,
        ENNReal.toReal (expMeasure qMinus (Set.Iic delta))) =
        ∏ _ : Fin coverSize,
          (1 - Real.exp (-(qMinus * delta))) := by
            apply Finset.prod_congr rfl
            intro i _
            exact hcoordinate i
    _ = (1 - Real.exp (-(qMinus * delta))) ^ coverSize :=
      by simp

/-- Independent baseline-cover clocks together with the first unmatched-event
clock. -/
noncomputable def successfulClockLaw
    (qMinus unmatchedRate : ℝ) (coverSize : ℕ) :
    Measure ((Fin coverSize → ℝ) × ℝ) :=
  (baselineCoverClockLaw qMinus coverSize).prod
    (expMeasure unmatchedRate)

/-- The baseline cover succeeds and no unmatched event occurs before `T`. -/
def successfulClockEvent (delta T : ℝ) (coverSize : ℕ) :
    Set ((Fin coverSize → ℝ) × ℝ) :=
  baselineCoverEvent delta coverSize ×ˢ Set.Ioi T

theorem successfulClockEvent_real
    (qMinus unmatchedRate delta T : ℝ) (coverSize : ℕ)
    (hqMinus : 0 < qMinus) (hunmatched : 0 < unmatchedRate)
    (hdelta : 0 ≤ delta) (hT : 0 ≤ T) :
    (successfulClockLaw qMinus unmatchedRate coverSize).real
        (successfulClockEvent delta T coverSize) =
      Real.exp (-(unmatchedRate * T)) *
        (1 - Real.exp (-(qMinus * delta))) ^ coverSize := by
  letI : IsProbabilityMeasure (expMeasure qMinus) :=
    isProbabilityMeasure_expMeasure hqMinus
  letI : IsProbabilityMeasure (expMeasure unmatchedRate) :=
    isProbabilityMeasure_expMeasure hunmatched
  unfold successfulClockLaw successfulClockEvent
  change ENNReal.toReal
      (((baselineCoverClockLaw qMinus coverSize).prod
        (expMeasure unmatchedRate))
        (baselineCoverEvent delta coverSize ×ˢ Set.Ioi T)) = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  rw [show ENNReal.toReal
      (baselineCoverClockLaw qMinus coverSize
        (baselineCoverEvent delta coverSize)) =
      (baselineCoverClockLaw qMinus coverSize).real
        (baselineCoverEvent delta coverSize) by rfl]
  rw [baselineCoverEvent_real qMinus delta coverSize hqMinus hdelta]
  rw [show ENNReal.toReal (expMeasure unmatchedRate (Set.Ioi T)) =
      (expMeasure unmatchedRate).real (Set.Ioi T) by rfl]
  rw [ExponentialCompensator.expMeasure_real_Ioi
    unmatchedRate T hunmatched hT]
  ring

/-- Substituting the total unmatched-rate bound and the cover horizon gives
exactly the manuscript's boxed finite-block minorization constant. -/
theorem successfulClockEvent_real_eq_minorizationConstant
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hedgeCount : 0 < edgeCount)
    (hqMinus : 0 < qMinus) (hqOrder : qMinus < qPlus)
    (hdelta : 0 < delta) :
    (successfulClockLaw qMinus
        (edgeCount * (qPlus - qMinus)) coverSize).real
      (successfulClockEvent delta ((coverSize : ℝ) * delta) coverSize) =
        minorizationConstant
          edgeCount qMinus qPlus delta coverSize := by
  rw [successfulClockEvent_real qMinus
    (edgeCount * (qPlus - qMinus)) delta
    ((coverSize : ℝ) * delta) coverSize hqMinus
    (mul_pos hedgeCount (sub_pos.mpr hqOrder)) hdelta.le
    (mul_nonneg (Nat.cast_nonneg _) hdelta.le)]
  unfold minorizationConstant
  congr 1
  ring

/-- When the upper and lower edge-rate bounds coincide there is no unmatched
clock, and the same boxed constant reduces to the baseline-cover
probability. -/
theorem baselineCoverEvent_real_eq_minorizationConstant_of_equalRates
    (edgeCount qMinus delta : ℝ) (coverSize : ℕ)
    (hqMinus : 0 < qMinus) (hdelta : 0 ≤ delta) :
    (baselineCoverClockLaw qMinus coverSize).real
        (baselineCoverEvent delta coverSize) =
      minorizationConstant
        edgeCount qMinus qMinus delta coverSize := by
  rw [baselineCoverEvent_real qMinus delta coverSize hqMinus hdelta]
  unfold minorizationConstant
  simp

end

end Renewal.FiniteBlockCoalescence
