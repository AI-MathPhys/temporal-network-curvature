import Renewal.AttractiveCoupling

/-!
# State-dependent thinning for the attractive coupling

This file turns the common/excess-rate decomposition into a genuine
three-point probability law.  At a dominating candidate clock, the upper
copy accepts a common reset, the lower copy accepts either that common reset
or the lower-copy excess reset, and the remaining mass is idle.
-/

open scoped BigOperators ENNReal
open Finset
open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

/-- The three possible outcomes of one dominating candidate clock. -/
inductive AttractiveCandidateMark where
  | idle
  | common
  | lowerOnly
  deriving DecidableEq, Fintype

instance : MeasurableSpace AttractiveCandidateMark := ⊤

instance : MeasurableSingletonClass AttractiveCandidateMark where
  measurableSet_singleton _ := MeasurableSet.of_discrete

/-- Real-valued masses of the common/excess thinning rule. -/
noncomputable def attractiveCandidateProbability
    (rLower rUpper Λ : ℝ) : AttractiveCandidateMark → ℝ
  | .idle => 1 - rLower / Λ
  | .common => rUpper / Λ
  | .lowerOnly => (rLower - rUpper) / Λ

theorem attractiveCandidateProbability_nonneg
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    ∀ mark, 0 ≤ attractiveCandidateProbability rLower rUpper Λ mark := by
  intro mark
  cases mark with
  | idle =>
      simp only [attractiveCandidateProbability]
      exact sub_nonneg.mpr ((div_le_one hΛ).2 hBound)
  | common =>
      simp only [attractiveCandidateProbability]
      exact div_nonneg hUpper hΛ.le
  | lowerOnly =>
      simp only [attractiveCandidateProbability]
      exact div_nonneg (sub_nonneg.mpr hOrder) hΛ.le

theorem sum_attractiveCandidateProbability
    {rLower rUpper Λ : ℝ} (hΛ : 0 < Λ) :
    ∑ mark, attractiveCandidateProbability rLower rUpper Λ mark = 1 := by
  have huniv : (Finset.univ : Finset AttractiveCandidateMark) =
      {.idle, .common, .lowerOnly} := by decide
  rw [huniv]
  simp [attractiveCandidateProbability]
  field_simp
  ring

/-- The normalized common/excess/idle law at one dominating candidate. -/
noncomputable def attractiveCandidatePMF
    (rLower rUpper Λ : ℝ)
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    PMF AttractiveCandidateMark :=
  PMF.ofFintype
    (fun mark => ENNReal.ofReal
      (attractiveCandidateProbability rLower rUpper Λ mark))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun mark _ =>
          attractiveCandidateProbability_nonneg hΛ hUpper hOrder hBound mark)]
      rw [sum_attractiveCandidateProbability hΛ]
      simp)

@[simp] theorem attractiveCandidatePMF_apply
    (rLower rUpper Λ : ℝ)
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ)
    (mark : AttractiveCandidateMark) :
    attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound mark =
      ENNReal.ofReal
        (attractiveCandidateProbability rLower rUpper Λ mark) := rfl

theorem attractiveCandidateProbability_upper_accept
    (rLower rUpper Λ : ℝ) :
    attractiveCandidateProbability rLower rUpper Λ .common =
      rUpper / Λ := rfl

theorem attractiveCandidateProbability_lower_accept
    (rLower rUpper Λ : ℝ) :
    attractiveCandidateProbability rLower rUpper Λ .common +
        attractiveCandidateProbability rLower rUpper Λ .lowerOnly =
      rLower / Λ := by
  simp [attractiveCandidateProbability]
  ring

theorem attractiveCandidatePMF_upper_accept
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound
        .common =
      ENNReal.ofReal (rUpper / Λ) := rfl

theorem attractiveCandidatePMF_lower_accept
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound
          .common +
        attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound
          .lowerOnly =
      ENNReal.ofReal (rLower / Λ) := by
  calc
    _ = ENNReal.ofReal
          (attractiveCandidateProbability rLower rUpper Λ .common) +
        ENNReal.ofReal
          (attractiveCandidateProbability rLower rUpper Λ .lowerOnly) := rfl
    _ = ENNReal.ofReal
          (attractiveCandidateProbability rLower rUpper Λ .common +
            attractiveCandidateProbability rLower rUpper Λ .lowerOnly) :=
      (ENNReal.ofReal_add
        (attractiveCandidateProbability_nonneg hΛ hUpper hOrder hBound .common)
        (attractiveCandidateProbability_nonneg hΛ hUpper hOrder hBound .lowerOnly)).symm
    _ = ENNReal.ofReal (rLower / Λ) := by
      rw [attractiveCandidateProbability_lower_accept]

/-- Whether the lower copy accepts a sampled candidate. -/
def AttractiveCandidateMark.lowerAccept : AttractiveCandidateMark → Bool
  | .idle => false
  | .common => true
  | .lowerOnly => true

/-- Whether the upper copy accepts a sampled candidate. -/
def AttractiveCandidateMark.upperAccept : AttractiveCandidateMark → Bool
  | .idle => false
  | .common => true
  | .lowerOnly => false

theorem tsum_attractiveCandidateMark
    (f : AttractiveCandidateMark → ℝ≥0∞) :
    ∑' mark, f mark = f .idle + f .common + f .lowerOnly := by
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset AttractiveCandidateMark) =
      {.idle, .common, .lowerOnly} := by decide
  rw [huniv]
  simp [add_assoc]

theorem attractiveCandidatePMF_map_lowerAccept_true
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.lowerAccept true =
      ENNReal.ofReal (rLower / Λ) := by
  rw [PMF.map_apply, tsum_attractiveCandidateMark]
  simp [AttractiveCandidateMark.lowerAccept,
    attractiveCandidatePMF_apply]
  exact attractiveCandidatePMF_lower_accept hΛ hUpper hOrder hBound

theorem attractiveCandidatePMF_map_upperAccept_true
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.upperAccept true =
      ENNReal.ofReal (rUpper / Λ) := by
  rw [PMF.map_apply, tsum_attractiveCandidateMark]
  simp [AttractiveCandidateMark.upperAccept,
    attractiveCandidatePMF_apply, attractiveCandidateProbability]

theorem attractiveCandidatePMF_map_lowerAccept_false
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.lowerAccept false =
      ENNReal.ofReal (1 - rLower / Λ) := by
  rw [PMF.map_apply, tsum_attractiveCandidateMark]
  simp [AttractiveCandidateMark.lowerAccept,
    attractiveCandidatePMF_apply, attractiveCandidateProbability]

theorem attractiveCandidatePMF_map_upperAccept_false
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.upperAccept false =
      ENNReal.ofReal (1 - rUpper / Λ) := by
  rw [PMF.map_apply, tsum_attractiveCandidateMark]
  simp [AttractiveCandidateMark.upperAccept,
    attractiveCandidatePMF_apply, attractiveCandidateProbability]
  calc
    ENNReal.ofReal (1 - rLower / Λ) +
        ENNReal.ofReal ((rLower - rUpper) / Λ) =
      ENNReal.ofReal
        ((1 - rLower / Λ) + (rLower - rUpper) / Λ) :=
      (ENNReal.ofReal_add
        (attractiveCandidateProbability_nonneg hΛ hUpper hOrder hBound .idle)
        (attractiveCandidateProbability_nonneg hΛ hUpper hOrder hBound
          .lowerOnly)).symm
    _ = ENNReal.ofReal (1 - rUpper / Λ) := by
      congr 1
      field_simp
      ring

/-- The ordinary accept/reject law of one single-copy candidate clock. -/
noncomputable def singleCandidateProbability
    (rate Λ : ℝ) : Bool → ℝ
  | false => 1 - rate / Λ
  | true => rate / Λ

theorem singleCandidateProbability_nonneg
    {rate Λ : ℝ} (hΛ : 0 < Λ) (hrate : 0 ≤ rate)
    (hBound : rate ≤ Λ) :
    ∀ accept, 0 ≤ singleCandidateProbability rate Λ accept := by
  intro accept
  cases accept with
  | false =>
      exact sub_nonneg.mpr ((div_le_one hΛ).2 hBound)
  | true =>
      exact div_nonneg hrate hΛ.le

theorem sum_singleCandidateProbability
    {rate Λ : ℝ} :
    ∑ accept, singleCandidateProbability rate Λ accept = 1 := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv]
  simp [singleCandidateProbability]

/-- Independently defined single-copy Bernoulli thinning PMF. -/
noncomputable def singleCandidatePMF
    (rate Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : 0 ≤ rate) (hBound : rate ≤ Λ) :
    PMF Bool :=
  PMF.ofFintype
    (fun accept => ENNReal.ofReal
      (singleCandidateProbability rate Λ accept))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun accept _ =>
          singleCandidateProbability_nonneg hΛ hrate hBound accept)]
      rw [sum_singleCandidateProbability]
      simp)

@[simp] theorem singleCandidatePMF_apply
    (rate Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : 0 ≤ rate) (hBound : rate ≤ Λ)
    (accept : Bool) :
    singleCandidatePMF rate Λ hΛ hrate hBound accept =
      ENNReal.ofReal (singleCandidateProbability rate Λ accept) := rfl

/-- The lower acceptance image of the attractive mark law is exactly the
ordinary single-copy thinning law at the lower rate. -/
theorem attractiveCandidatePMF_map_lowerAccept
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.lowerAccept =
      singleCandidatePMF rLower Λ hΛ (hUpper.trans hOrder) hBound := by
  apply PMF.ext
  intro accept
  cases accept with
  | false =>
      rw [attractiveCandidatePMF_map_lowerAccept_false,
        singleCandidatePMF_apply]
      rfl
  | true =>
      rw [attractiveCandidatePMF_map_lowerAccept_true,
        singleCandidatePMF_apply]
      rfl

/-- The upper acceptance image is exactly the ordinary single-copy thinning
law at the upper rate. -/
theorem attractiveCandidatePMF_map_upperAccept
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
        AttractiveCandidateMark.upperAccept =
      singleCandidatePMF rUpper Λ hΛ hUpper (hOrder.trans hBound) := by
  apply PMF.ext
  intro accept
  cases accept with
  | false =>
      rw [attractiveCandidatePMF_map_upperAccept_false,
        singleCandidatePMF_apply]
      rfl
  | true =>
      rw [attractiveCandidatePMF_map_upperAccept_true,
        singleCandidatePMF_apply]
      rfl

/-- Interpret a candidate mark as the corresponding graphical operation. -/
def AttractiveCandidateMark.operation
    {V : Type*} (edge : Hyperedge V) :
    AttractiveCandidateMark → AttractiveOperation V
  | .idle => .flow 0
  | .common => .commonReset edge
  | .lowerOnly => .lowerReset edge

/-- The ordinary single-copy reset corresponding to a Boolean accept mark. -/
def applySingleCandidateMark
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (age : V → ℝ) (accept : Bool) : V → ℝ :=
  if accept then resetEdge edge age else age

/-- Pointwise paired post-candidate law before introducing a state-space
kernel. -/
noncomputable def attractiveCandidateNextPMF
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (pair : (V → ℝ) × (V → ℝ))
    (rLower rUpper Λ : ℝ)
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    PMF ((V → ℝ) × (V → ℝ)) :=
  (attractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder hBound).map
    (fun mark => applyAttractiveOperation (mark.operation edge) pair)

/-- Independently defined pointwise single-copy post-candidate law. -/
noncomputable def singleCandidateNextPMF
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (age : V → ℝ)
    (rate Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : 0 ≤ rate) (hBound : rate ≤ Λ) :
    PMF (V → ℝ) :=
  (singleCandidatePMF rate Λ hΛ hrate hBound).map
    (applySingleCandidateMark edge age)

theorem attractiveCandidateNextPMF_map_fst
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (pair : (V → ℝ) × (V → ℝ))
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidateNextPMF edge pair rLower rUpper Λ hΛ hUpper
        hOrder hBound).map Prod.fst =
      singleCandidateNextPMF edge pair.1 rLower Λ hΛ
        (hUpper.trans hOrder) hBound := by
  unfold attractiveCandidateNextPMF singleCandidateNextPMF
  rw [PMF.map_comp]
  have hfactor :
      (Prod.fst ∘ fun mark =>
        applyAttractiveOperation (mark.operation edge) pair) =
      (applySingleCandidateMark edge pair.1) ∘
        AttractiveCandidateMark.lowerAccept := by
    funext mark
    cases mark <;>
      simp [AttractiveCandidateMark.operation,
        AttractiveCandidateMark.lowerAccept, applyAttractiveOperation,
        applySingleCandidateMark]
  rw [hfactor, ← PMF.map_comp,
    attractiveCandidatePMF_map_lowerAccept]

theorem attractiveCandidateNextPMF_map_snd
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (pair : (V → ℝ) × (V → ℝ))
    {rLower rUpper Λ : ℝ}
    (hΛ : 0 < Λ) (hUpper : 0 ≤ rUpper)
    (hOrder : rUpper ≤ rLower) (hBound : rLower ≤ Λ) :
    (attractiveCandidateNextPMF edge pair rLower rUpper Λ hΛ hUpper
        hOrder hBound).map Prod.snd =
      singleCandidateNextPMF edge pair.2 rUpper Λ hΛ hUpper
        (hOrder.trans hBound) := by
  unfold attractiveCandidateNextPMF singleCandidateNextPMF
  rw [PMF.map_comp]
  have hfactor :
      (Prod.snd ∘ fun mark =>
        applyAttractiveOperation (mark.operation edge) pair) =
      (applySingleCandidateMark edge pair.2) ∘
        AttractiveCandidateMark.upperAccept := by
    funext mark
    cases mark <;>
      simp [AttractiveCandidateMark.operation,
        AttractiveCandidateMark.upperAccept, applyAttractiveOperation,
        applySingleCandidateMark]
  rw [hfactor, ← PMF.map_comp,
    attractiveCandidatePMF_map_upperAccept]

@[simp] theorem attractiveCandidateMark_operation_valid
    {V : Type*} (edge : Hyperedge V) (mark : AttractiveCandidateMark) :
    (mark.operation edge).Valid := by
  cases mark <;> simp [AttractiveCandidateMark.operation,
    AttractiveOperation.Valid]

theorem apply_attractiveCandidateMark_preserves_order
    {V : Type*} [DecidableEq V]
    (edge : Hyperedge V) (mark : AttractiveCandidateMark)
    (pair : (V → ℝ) × (V → ℝ))
    (hpair : OrderedNonnegativePair pair) :
    OrderedNonnegativePair
      (applyAttractiveOperation (mark.operation edge) pair) :=
  applyAttractiveOperation_preserves_order (mark.operation edge) pair
    (attractiveCandidateMark_operation_valid edge mark) hpair

section StateDependentKernel

variable {State : Type*} [MeasurableSpace State]

theorem measurable_attractiveCandidateProbability
    (rLower rUpper : State → ℝ) (hrLower : Measurable rLower)
    (hrUpper : Measurable rUpper) (Λ : ℝ)
    (mark : AttractiveCandidateMark) :
    Measurable (fun state =>
      attractiveCandidateProbability (rLower state) (rUpper state) Λ mark) := by
  cases mark with
  | idle =>
      exact measurable_const.sub (hrLower.div_const Λ)
  | common =>
      exact hrUpper.div_const Λ
  | lowerOnly =>
      exact (hrLower.sub hrUpper).div_const Λ

/-- A measurable family of three-way attractive thinning laws. -/
noncomputable def stateDependentAttractiveCandidatePMF
    (rLower rUpper : State → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (hUpper : ∀ state, 0 ≤ rUpper state)
    (hOrder : ∀ state, rUpper state ≤ rLower state)
    (hBound : ∀ state, rLower state ≤ Λ)
    (state : State) : PMF AttractiveCandidateMark :=
  attractiveCandidatePMF (rLower state) (rUpper state) Λ hΛ
    (hUpper state) (hOrder state) (hBound state)

omit [MeasurableSpace State] in
@[simp] theorem stateDependentAttractiveCandidatePMF_apply
    (rLower rUpper : State → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (hUpper : ∀ state, 0 ≤ rUpper state)
    (hOrder : ∀ state, rUpper state ≤ rLower state)
    (hBound : ∀ state, rLower state ≤ Λ)
    (state : State) (mark : AttractiveCandidateMark) :
    stateDependentAttractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder
        hBound state mark =
      ENNReal.ofReal
        (attractiveCandidateProbability
          (rLower state) (rUpper state) Λ mark) := rfl

/-- The common/excess thinning family as an actual state-dependent Markov
kernel on its finite mark space. -/
noncomputable def stateDependentAttractiveCandidateKernel
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (rLower rUpper : State → ℝ)
    (hrLower : Measurable rLower) (hrUpper : Measurable rUpper)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hUpper : ∀ state, 0 ≤ rUpper state)
    (hOrder : ∀ state, rUpper state ≤ rLower state)
    (hBound : ∀ state, rLower state ≤ Λ) :
    Kernel State AttractiveCandidateMark where
  toFun state :=
    (stateDependentAttractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder
      hBound state).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro mark hmark
    by_cases hm : mark ∈ s
    · simp only [Set.indicator_of_mem hm,
        stateDependentAttractiveCandidatePMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_attractiveCandidateProbability rLower rUpper
          hrLower hrUpper Λ mark)
    · simp [Set.indicator_of_notMem hm]

theorem stateDependentAttractiveCandidateKernel_isMarkov
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (rLower rUpper : State → ℝ)
    (hrLower : Measurable rLower) (hrUpper : Measurable rUpper)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hUpper : ∀ state, 0 ≤ rUpper state)
    (hOrder : ∀ state, rUpper state ≤ rLower state)
    (hBound : ∀ state, rLower state ≤ Λ) :
    IsMarkovKernel
      (stateDependentAttractiveCandidateKernel rLower rUpper hrLower hrUpper
        Λ hΛ hUpper hOrder hBound) := by
  constructor
  intro state
  change IsProbabilityMeasure
    ((stateDependentAttractiveCandidatePMF rLower rUpper Λ hΛ hUpper hOrder
      hBound state).toMeasure)
  infer_instance

end StateDependentKernel

section ModelRates

variable {V : Type*}

/-- Ordered nonnegative pairs are the natural state space of the attractive
two-copy process. -/
def OrderedPairState (V : Type*) :=
  {pair : (V → ℝ) × (V → ℝ) // OrderedNonnegativePair pair}

instance [MeasurableSpace (V → ℝ)] :
    MeasurableSpace (OrderedPairState V) :=
  MeasurableSpace.comap Subtype.val inferInstance

/-- Ordered finite-PDMP edge rates satisfy exactly the hypotheses of the
three-way thinning law once a common dominating rate is supplied. -/
theorem edgeRates_admissible_for_attractiveCandidate
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (edge : Hyperedge V)
    (Λ : ℝ) (hBound : edgeIntensity coefficient hazard x edge ≤ Λ) :
    0 ≤ edgeIntensity coefficient hazard y edge ∧
      edgeIntensity coefficient hazard y edge ≤
        edgeIntensity coefficient hazard x edge ∧
      edgeIntensity coefficient hazard x edge ≤ Λ := by
  exact ⟨edgeIntensity_nonneg coefficient hazard hcoefficient hhazard y edge,
    edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
      x y hxy edge, hBound⟩

/-- The statewise attractive candidate PMF for one hyperedge. -/
noncomputable def edgeAttractiveCandidatePMF
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (edge : Hyperedge V)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : edgeIntensity coefficient hazard x edge ≤ Λ) :
    PMF AttractiveCandidateMark := by
  have h := edgeRates_admissible_for_attractiveCandidate coefficient hazard
    hcoefficient hhazard hanti x y hxy edge Λ hBound
  exact attractiveCandidatePMF
    (edgeIntensity coefficient hazard x edge)
    (edgeIntensity coefficient hazard y edge) Λ
    hΛ h.1 h.2.1 h.2.2

section EdgeKernel

variable [Fintype V] [DecidableEq V]

/-- Apply one sampled candidate mark to an ordered pair. -/
def applyAttractiveCandidateMark
    (edge : Hyperedge V)
    (input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark) :
    (V → ℝ) × (V → ℝ) :=
  applyAttractiveOperation (input.2.operation edge) input.1

theorem measurable_applyAttractiveCandidateMark
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (edge : Hyperedge V) :
    Measurable (applyAttractiveCandidateMark edge :
      (((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark) →
        (V → ℝ) × (V → ℝ)) := by
  have hidle : MeasurableSet
      {input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark |
        input.2 = .idle} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hcommon : MeasurableSet
      {input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark |
        input.2 = .common} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hlowerOriginal : Measurable
      (fun input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark =>
        input.1.1) :=
    measurable_fst.comp measurable_fst
  have hupperOriginal : Measurable
      (fun input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark =>
        input.1.2) :=
    measurable_snd.comp measurable_fst
  have hlowerReset : Measurable
      (fun input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark =>
        resetEdge edge input.1.1) :=
    (measurable_resetEdge edge).comp hlowerOriginal
  have hupperReset : Measurable
      (fun input : ((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark =>
        resetEdge edge input.1.2) :=
    (measurable_resetEdge edge).comp hupperOriginal
  rw [show (applyAttractiveCandidateMark edge :
      (((V → ℝ) × (V → ℝ)) × AttractiveCandidateMark) →
        (V → ℝ) × (V → ℝ)) =
      fun input =>
        (if input.2 = .idle then input.1.1
          else resetEdge edge input.1.1,
        if input.2 = .common then resetEdge edge input.1.2
          else input.1.2) by
    funext input
    rcases input with ⟨pair, mark⟩
    cases mark <;>
      simp [applyAttractiveCandidateMark, AttractiveCandidateMark.operation,
        applyAttractiveOperation]]
  exact
    (Measurable.piecewise hidle hlowerOriginal hlowerReset).prodMk
      (Measurable.piecewise hcommon hupperReset hupperOriginal)

/-- Apply one candidate mark and retain the proof that the pair remains in
the ordered nonnegative state space. -/
def applyOrderedAttractiveCandidateMark
    (edge : Hyperedge V)
    (input : OrderedPairState V × AttractiveCandidateMark) :
    OrderedPairState V :=
  ⟨applyAttractiveCandidateMark edge (input.1.1, input.2),
    apply_attractiveCandidateMark_preserves_order edge input.2
      input.1.1 input.1.property⟩

theorem measurable_applyOrderedAttractiveCandidateMark
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (edge : Hyperedge V) :
    Measurable (applyOrderedAttractiveCandidateMark edge :
      OrderedPairState V × AttractiveCandidateMark → OrderedPairState V) := by
  apply Measurable.subtype_mk
  exact (measurable_applyAttractiveCandidateMark edge).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- The common/excess thinning law of one edge as a measurable kernel on
ordered age pairs. -/
noncomputable def edgeAttractiveCandidateKernel
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    Kernel (OrderedPairState V) AttractiveCandidateMark := by
  let rLower : OrderedPairState V → ℝ :=
    fun state => edgeIntensity coefficient hazard state.1.1 edge
  let rUpper : OrderedPairState V → ℝ :=
    fun state => edgeIntensity coefficient hazard state.1.2 edge
  have hrLower : Measurable rLower := by
    exact (measurable_edgeIntensity coefficient hazard
      hhazardMeasurable edge).comp
        (measurable_fst.comp measurable_subtype_coe)
  have hrUpper : Measurable rUpper := by
    exact (measurable_edgeIntensity coefficient hazard
      hhazardMeasurable edge).comp
        (measurable_snd.comp measurable_subtype_coe)
  exact stateDependentAttractiveCandidateKernel rLower rUpper
    hrLower hrUpper Λ hΛ
    (fun state =>
      edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
        state.1.2 edge)
    (fun state =>
      edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
        state.1.1 state.1.2 state.property.2 edge)
    hBound

omit [DecidableEq V] in
theorem edgeAttractiveCandidateKernel_apply_eq_toMeasure
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ)
    (state : OrderedPairState V) :
    edgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state =
      (edgeAttractiveCandidatePMF coefficient hazard hcoefficient hhazard
        hanti state.1.1 state.1.2 state.property.2 edge Λ hΛ
        (hBound state)).toMeasure := by
  rfl

omit [DecidableEq V] in
theorem edgeAttractiveCandidateKernel_isMarkov
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    IsMarkovKernel
      (edgeAttractiveCandidateKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound) := by
  unfold edgeAttractiveCandidateKernel
  exact stateDependentAttractiveCandidateKernel_isMarkov _ _ _ _ _
    hΛ _ _ hBound

/-- One actual state-to-state step of the attractive graphical coupling. -/
noncomputable def edgeAttractiveTransitionKernel
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    Kernel (OrderedPairState V) (OrderedPairState V) := by
  let markKernel :=
    edgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    edgeAttractiveCandidateKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ hBound
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
      (Kernel.prodMkLeft (OrderedPairState V) markKernel))
    (applyOrderedAttractiveCandidateMark edge)

theorem edgeAttractiveTransitionKernel_apply
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ)
    (state : OrderedPairState V) :
    edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state =
      (edgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state).map
        (fun mark => applyOrderedAttractiveCandidateMark edge (state, mark)) := by
  let markKernel :=
    edgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    edgeAttractiveCandidateKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ hBound
  unfold edgeAttractiveTransitionKernel
  rw [Kernel.map_apply _ (measurable_applyOrderedAttractiveCandidateMark edge)]
  ext s hs
  have houtput : Measurable
      (fun mark : AttractiveCandidateMark =>
        applyOrderedAttractiveCandidateMark edge (state, mark)) :=
    (measurable_applyOrderedAttractiveCandidateMark edge).comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply
    (measurable_applyOrderedAttractiveCandidateMark edge) hs]
  rw [Measure.map_apply houtput hs]
  have hpre : MeasurableSet
      (applyOrderedAttractiveCandidateMark edge ⁻¹' s) :=
    hs.preimage (measurable_applyOrderedAttractiveCandidateMark edge)
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (OrderedPairState V) markKernel)
      hpre state

theorem edgeAttractiveTransitionKernel_map_val
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ)
    (state : OrderedPairState V) :
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state).map Subtype.val =
      (attractiveCandidateNextPMF edge state.1
        (edgeIntensity coefficient hazard state.1.1 edge)
        (edgeIntensity coefficient hazard state.1.2 edge) Λ hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          state.1.2 edge)
        (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
          state.1.1 state.1.2 state.property.2 edge)
        (hBound state)).toMeasure := by
  rw [edgeAttractiveTransitionKernel_apply]
  let output : AttractiveCandidateMark → OrderedPairState V :=
    fun mark => applyOrderedAttractiveCandidateMark edge (state, mark)
  have houtput : Measurable output :=
    (measurable_applyOrderedAttractiveCandidateMark edge).comp
      (measurable_const.prodMk measurable_id)
  change Measure.map Subtype.val
      (Measure.map output
        (edgeAttractiveCandidateKernel coefficient hazard hcoefficient
          hhazard hhazardMeasurable hanti edge Λ hΛ hBound state)) = _
  rw [Measure.map_map measurable_subtype_coe houtput]
  rw [edgeAttractiveCandidateKernel_apply_eq_toMeasure]
  rw [PMF.toMeasure_map (Subtype.val ∘ output) _
    (measurable_subtype_coe.comp houtput)]
  rfl

theorem edgeAttractiveTransitionKernel_map_lower
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ)
    (state : OrderedPairState V) :
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state).map
        (fun next => next.1.1) =
      (singleCandidateNextPMF edge state.1.1
        (edgeIntensity coefficient hazard state.1.1 edge) Λ hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          state.1.1 edge)
        (hBound state)).toMeasure := by
  let pairedNext := attractiveCandidateNextPMF edge state.1
    (edgeIntensity coefficient hazard state.1.1 edge)
    (edgeIntensity coefficient hazard state.1.2 edge) Λ hΛ
    (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
      state.1.2 edge)
    (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
      state.1.1 state.1.2 state.property.2 edge)
    (hBound state)
  change Measure.map (Prod.fst ∘ Subtype.val)
      (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state) = _
  calc
    _ = Measure.map Prod.fst
        ((edgeAttractiveTransitionKernel coefficient hazard hcoefficient
          hhazard hhazardMeasurable hanti edge Λ hΛ hBound state).map
            Subtype.val) :=
      (Measure.map_map measurable_fst measurable_subtype_coe).symm
    _ = Measure.map Prod.fst pairedNext.toMeasure := by
      rw [edgeAttractiveTransitionKernel_map_val]
    _ = (pairedNext.map Prod.fst).toMeasure :=
      PMF.toMeasure_map Prod.fst pairedNext measurable_fst
    _ = _ := congrArg PMF.toMeasure
      (attractiveCandidateNextPMF_map_fst edge state.1 hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          state.1.2 edge)
        (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
          state.1.1 state.1.2 state.property.2 edge)
        (hBound state))

theorem edgeAttractiveTransitionKernel_map_upper
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ)
    (state : OrderedPairState V) :
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state).map
        (fun next => next.1.2) =
      (singleCandidateNextPMF edge state.1.2
        (edgeIntensity coefficient hazard state.1.2 edge) Λ hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          state.1.2 edge)
        ((edgeIntensity_antitone coefficient hazard hcoefficient hhazard
          hanti state.1.1 state.1.2 state.property.2 edge).trans
            (hBound state))).toMeasure := by
  let pairedNext := attractiveCandidateNextPMF edge state.1
    (edgeIntensity coefficient hazard state.1.1 edge)
    (edgeIntensity coefficient hazard state.1.2 edge) Λ hΛ
    (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
      state.1.2 edge)
    (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
      state.1.1 state.1.2 state.property.2 edge)
    (hBound state)
  change Measure.map (Prod.snd ∘ Subtype.val)
      (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
        hhazardMeasurable hanti edge Λ hΛ hBound state) = _
  calc
    _ = Measure.map Prod.snd
        ((edgeAttractiveTransitionKernel coefficient hazard hcoefficient
          hhazard hhazardMeasurable hanti edge Λ hΛ hBound state).map
            Subtype.val) :=
      (Measure.map_map measurable_snd measurable_subtype_coe).symm
    _ = Measure.map Prod.snd pairedNext.toMeasure := by
      rw [edgeAttractiveTransitionKernel_map_val]
    _ = (pairedNext.map Prod.snd).toMeasure :=
      PMF.toMeasure_map Prod.snd pairedNext measurable_snd
    _ = _ := congrArg PMF.toMeasure
      (attractiveCandidateNextPMF_map_snd edge state.1 hΛ
        (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
          state.1.2 edge)
        (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
          state.1.1 state.1.2 state.property.2 edge)
        (hBound state))

theorem edgeAttractiveTransitionKernel_isMarkov
    [MeasurableSpace AttractiveCandidateMark]
    [MeasurableSingletonClass AttractiveCandidateMark]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    IsMarkovKernel
      (edgeAttractiveTransitionKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound) := by
  let markKernel :=
    edgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound
  letI : IsMarkovKernel markKernel :=
    edgeAttractiveCandidateKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ hBound
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
        (Kernel.prodMkLeft (OrderedPairState V) markKernel))
      (applyOrderedAttractiveCandidateMark edge))
  exact Kernel.IsMarkovKernel.map _
    (measurable_applyOrderedAttractiveCandidateMark edge)

end EdgeKernel

end ModelRates

end Renewal.FinitePDMP
