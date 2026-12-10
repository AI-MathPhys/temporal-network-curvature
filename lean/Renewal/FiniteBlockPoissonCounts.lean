import Renewal.FiniteBlockTimedSplit
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Independent Poisson-count witness for finite-block coalescence

The successful finite-block event can be represented directly with
independent Poisson counts: every prescribed baseline edge has at least one
ring in its assigned interval, while the aggregate residual proposal clock
has no ring before the cover horizon.  This file constructs that probability
space and proves the exact boxed probability.
-/

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace Renewal.FiniteBlockCoalescence

noncomputable section

/-- Poisson parameter corresponding to a real nonnegative rate over a
nonnegative time interval. -/
def poissonWindowParameter
    (rate time : ℝ) (hrate : 0 ≤ rate) (htime : 0 ≤ time) : ℝ≥0 :=
  ⟨rate * time, mul_nonneg hrate htime⟩

@[simp] theorem poissonWindowParameter_coe
    (rate time : ℝ) (hrate : 0 ≤ rate) (htime : 0 ≤ time) :
    ((poissonWindowParameter rate time hrate htime : ℝ≥0) : ℝ) =
      rate * time := rfl

/-- Independent baseline-ring counts, one for each prescribed cover
interval. -/
noncomputable def baselineCoverCountLaw
    (qMinus delta : ℝ) (hqMinus : 0 ≤ qMinus) (hdelta : 0 ≤ delta)
    (coverSize : ℕ) :
    Measure (Fin coverSize → ℕ) :=
  Measure.pi fun _ : Fin coverSize =>
    poissonMeasure
      (poissonWindowParameter qMinus delta hqMinus hdelta)

/-- Every prescribed baseline edge rings at least once in its assigned
interval. -/
def baselineCoverCountEvent (coverSize : ℕ) :
    Set (Fin coverSize → ℕ) :=
  Set.pi Set.univ fun _ => {count | 1 ≤ count}

theorem measurableSet_baselineCoverCountEvent (coverSize : ℕ) :
    MeasurableSet (baselineCoverCountEvent coverSize) :=
  MeasurableSet.pi (Set.toFinite Set.univ).to_countable fun _ _ =>
    MeasurableSet.of_discrete

/-- A Poisson count is positive with probability `1-exp(-parameter)`. -/
theorem poissonMeasure_real_count_pos (parameter : ℝ≥0) :
    (poissonMeasure parameter).real {count : ℕ | 1 ≤ count} =
      1 - Real.exp (-(parameter : ℝ)) := by
  have hset :
      {count : ℕ | 1 ≤ count} = ({0} : Set ℕ)ᶜ := by
    ext count
    simp
    omega
  rw [hset, measureReal_compl (MeasurableSet.singleton 0),
    poissonMeasure_real_singleton]
  simp

/-- Exact probability that all prescribed baseline intervals contain a
ring. -/
theorem baselineCoverCountEvent_real
    (qMinus delta : ℝ) (hqMinus : 0 ≤ qMinus) (hdelta : 0 ≤ delta)
    (coverSize : ℕ) :
    (baselineCoverCountLaw qMinus delta hqMinus hdelta coverSize).real
        (baselineCoverCountEvent coverSize) =
      (1 - Real.exp (-(qMinus * delta))) ^ coverSize := by
  unfold baselineCoverCountLaw baselineCoverCountEvent
  change ENNReal.toReal
      ((Measure.pi fun _ : Fin coverSize =>
        poissonMeasure
          (poissonWindowParameter qMinus delta hqMinus hdelta))
        (Set.pi Set.univ fun _ => {count : ℕ | 1 ≤ count})) = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  calc
    (∏ _i : Fin coverSize,
        (poissonMeasure
          (poissonWindowParameter qMinus delta hqMinus hdelta)).real
            {count : ℕ | 1 ≤ count}) =
        ∏ _i : Fin coverSize,
          (1 - Real.exp (-(qMinus * delta))) := by
            apply Finset.prod_congr rfl
            intro i _
            rw [poissonMeasure_real_count_pos]
            rfl
    _ = (1 - Real.exp (-(qMinus * delta))) ^ coverSize := by simp

/-- Independent baseline counts and the aggregate residual-proposal count. -/
noncomputable def successfulPoissonCountLaw
    (qMinus residualRate delta T : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hdelta : 0 ≤ delta) (hT : 0 ≤ T)
    (coverSize : ℕ) :
    Measure ((Fin coverSize → ℕ) × ℕ) :=
  (baselineCoverCountLaw qMinus delta hqMinus hdelta coverSize).prod
    (poissonMeasure
      (poissonWindowParameter residualRate T hresidualRate hT))

/-- Successful independent-Poisson graphical count event. -/
def successfulPoissonCountEvent (coverSize : ℕ) :
    Set ((Fin coverSize → ℕ) × ℕ) :=
  baselineCoverCountEvent coverSize ×ˢ ({0} : Set ℕ)

theorem measurableSet_successfulPoissonCountEvent (coverSize : ℕ) :
    MeasurableSet (successfulPoissonCountEvent coverSize) :=
  (measurableSet_baselineCoverCountEvent coverSize).prod
    (MeasurableSet.singleton 0)

/-- Exact product probability of the baseline-cover/no-residual event. -/
theorem successfulPoissonCountEvent_real
    (qMinus residualRate delta T : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hdelta : 0 ≤ delta) (hT : 0 ≤ T)
    (coverSize : ℕ) :
    (successfulPoissonCountLaw qMinus residualRate delta T
        hqMinus hresidualRate hdelta hT coverSize).real
      (successfulPoissonCountEvent coverSize) =
        Real.exp (-(residualRate * T)) *
          (1 - Real.exp (-(qMinus * delta))) ^ coverSize := by
  unfold successfulPoissonCountLaw successfulPoissonCountEvent
  change ENNReal.toReal
      (((baselineCoverCountLaw qMinus delta hqMinus hdelta coverSize).prod
        (poissonMeasure
          (poissonWindowParameter residualRate T hresidualRate hT)))
        (baselineCoverCountEvent coverSize ×ˢ ({0} : Set ℕ))) = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  rw [show ENNReal.toReal
      (baselineCoverCountLaw qMinus delta hqMinus hdelta coverSize
        (baselineCoverCountEvent coverSize)) =
      (baselineCoverCountLaw qMinus delta hqMinus hdelta coverSize).real
        (baselineCoverCountEvent coverSize) by rfl]
  rw [baselineCoverCountEvent_real qMinus delta hqMinus hdelta coverSize]
  rw [show ENNReal.toReal
      (poissonMeasure
        (poissonWindowParameter residualRate T hresidualRate hT)
        ({0} : Set ℕ)) =
      (poissonMeasure
        (poissonWindowParameter residualRate T hresidualRate hT)).real
        ({0} : Set ℕ) by rfl]
  rw [poissonMeasure_real_singleton]
  simp
  ring

/-- With the manuscript's residual-rate bound and cover horizon, the
independent Poisson-count event has exactly the boxed minorization
probability. -/
theorem successfulPoissonCountEvent_real_eq_minorizationConstant
    (edgeCount qMinus qPlus delta : ℝ) (coverSize : ℕ)
    (hedgeCount : 0 ≤ edgeCount)
    (hqMinus : 0 ≤ qMinus) (hqOrder : qMinus ≤ qPlus)
    (hdelta : 0 ≤ delta) :
    (successfulPoissonCountLaw qMinus
        (edgeCount * (qPlus - qMinus)) delta
        ((coverSize : ℝ) * delta)
        hqMinus (mul_nonneg hedgeCount (sub_nonneg.mpr hqOrder))
        hdelta (mul_nonneg (Nat.cast_nonneg _) hdelta) coverSize).real
      (successfulPoissonCountEvent coverSize) =
        minorizationConstant edgeCount qMinus qPlus delta coverSize := by
  rw [successfulPoissonCountEvent_real]
  unfold minorizationConstant
  congr 1
  ring

/-- Membership in the successful count event supplies a ring for every
prescribed cover interval and no residual proposal. -/
theorem successfulPoissonCountEvent_spec
    {coverSize : ℕ} {sample : (Fin coverSize → ℕ) × ℕ}
    (hsample : sample ∈ successfulPoissonCountEvent coverSize) :
    (∀ i, 1 ≤ sample.1 i) ∧ sample.2 = 0 := by
  exact ⟨fun i => hsample.1 i (Set.mem_univ i), hsample.2⟩

/-! ## Deterministic schedule carried by the count witness -/

/-- List one baseline common reset for every ring counted in each prescribed
cover interval.  The outer order is the order of the assigned intervals. -/
def baselineCountSchedule
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (counts : Fin coverSize → ℕ) :
    List (FinitePDMP.AttractiveOperation V) :=
  (List.ofFn fun i =>
    List.replicate (counts i)
      (.commonReset (cover i))).flatten

theorem commonReset_mem_baselineCountSchedule
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (counts : Fin coverSize → ℕ) (i : Fin coverSize)
    (hcount : 1 ≤ counts i) :
    .commonReset (cover i) ∈ baselineCountSchedule cover counts := by
  unfold baselineCountSchedule
  rw [List.mem_flatten]
  refine ⟨List.replicate (counts i) (.commonReset (cover i)), ?_, ?_⟩
  · rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  · simp [Nat.ne_of_gt hcount]

theorem baselineCountSchedule_hasNoLower
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (counts : Fin coverSize → ℕ) :
    HasNoLowerReset (baselineCountSchedule cover counts) := by
  intro edge hedge
  unfold baselineCountSchedule at hedge
  rw [List.mem_flatten] at hedge
  obtain ⟨operations, hoperations, hedge⟩ := hedge
  rw [List.mem_ofFn] at hoperations
  obtain ⟨i, rfl⟩ := hoperations
  simp at hedge

theorem baselineCountSchedule_vertices_eq_univ
    {V : Type*} {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (counts : Fin coverSize → ℕ)
    (hcounts : ∀ i, 1 ≤ counts i) :
    commonResetVertices (baselineCountSchedule cover counts) = Set.univ := by
  ext u
  constructor
  · exact fun _ => Set.mem_univ u
  · intro _
    obtain ⟨i, hui⟩ := hcover u
    rw [mem_commonResetVertices_iff]
    exact ⟨cover i,
      commonReset_mem_baselineCountSchedule cover counts i (hcounts i), hui⟩

/-- On the successful Poisson-count event, the actual counted baseline
schedule contains a complete common-reset cover and therefore coalesces every
pair of initial age configurations. -/
theorem successfulPoissonCountSchedule_coalesces
    {V : Type*} [DecidableEq V] {coverSize : ℕ}
    (cover : Fin coverSize → Hyperedge V)
    (hcover : ∀ u : V, ∃ i, u ∈ cover i)
    (sample : (Fin coverSize → ℕ) × ℕ)
    (hsample : sample ∈ successfulPoissonCountEvent coverSize)
    (pair : (V → ℝ) × (V → ℝ)) :
    (FinitePDMP.applyAttractiveSchedule
      (baselineCountSchedule cover sample.1) pair).1 =
      (FinitePDMP.applyAttractiveSchedule
        (baselineCountSchedule cover sample.1) pair).2 := by
  have hspec := successfulPoissonCountEvent_spec hsample
  exact applyAttractiveSchedule_coalesces_of_commonReset_cover
    (baselineCountSchedule cover sample.1) pair
    (baselineCountSchedule_hasNoLower cover sample.1)
    (baselineCountSchedule_vertices_eq_univ cover hcover sample.1 hspec.1)

end

end Renewal.FiniteBlockCoalescence
