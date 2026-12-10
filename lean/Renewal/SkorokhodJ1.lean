import Renewal.RightContinuousPath
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Finite-horizon Skorokhod J1 discrepancy

Mathlib does not currently provide a càdlàg/Skorokhod path space.  This file
starts the paper-specific construction on a compact real interval.  Time
changes are increasing order isomorphisms of the interval.  Distortion and
path mismatch are measured in extended distance, so the definitions make
sense before any boundedness theorem is imposed on the paths.
-/

open Set
open Filter
open scoped ENNReal

namespace Renewal
namespace SkorokhodJ1

noncomputable section

/-- Increasing bijective time changes of the physical interval `[0,T]`. -/
abbrev TimeChange (T : ℝ) :=
  Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T

/-- Identity time change. -/
def TimeChange.refl (T : ℝ) : TimeChange T :=
  OrderIso.refl _

/-- Composition of increasing time changes. -/
def TimeChange.comp {T : ℝ} (later earlier : TimeChange T) :
    TimeChange T :=
  earlier.trans later

@[simp] theorem TimeChange.refl_apply (T : ℝ)
    (t : Set.Icc (0 : ℝ) T) :
    TimeChange.refl T t = t := rfl

@[simp] theorem TimeChange.comp_apply {T : ℝ}
    (later earlier : TimeChange T) (t : Set.Icc (0 : ℝ) T) :
    TimeChange.comp later earlier t = later (earlier t) := rfl

/-- Uniform extended displacement of a time change from the identity. -/
noncomputable def timeDistortion {T : ℝ} (change : TimeChange T) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) T,
    edist ((change t : Set.Icc (0 : ℝ) T) : ℝ) (t : ℝ)

/-- Uniform extended mismatch after applying a time change to the second
path. -/
noncomputable def pathDiscrepancy
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) (change : TimeChange T) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) T, edist (first t) (second (change t))

/-- Skorokhod J1 extended discrepancy, defined by optimizing over increasing
time changes. -/
noncomputable def edist
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) : ℝ≥0∞ :=
  ⨅ change : TimeChange T,
    max (timeDistortion change)
      (pathDiscrepancy first second change)

@[simp] theorem timeDistortion_refl (T : ℝ) :
    timeDistortion (TimeChange.refl T) = 0 := by
  unfold timeDistortion
  simp

@[simp] theorem pathDiscrepancy_refl_right
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) :
    pathDiscrepancy first second (TimeChange.refl T) =
      ⨆ t, EDist.edist (first t) (second t) := by
  unfold pathDiscrepancy
  simp

/-- Every supplied time change gives an upper bound on the optimized J1
discrepancy. -/
theorem edist_le_change
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) (change : TimeChange T) :
    edist first second ≤
      max (timeDistortion change)
        (pathDiscrepancy first second change) := by
  unfold edist
  exact iInf_le _ change

@[simp] theorem pathDiscrepancy_self_refl
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (path : Set.Icc (0 : ℝ) T → Y) :
    pathDiscrepancy path path (TimeChange.refl T) = 0 := by
  unfold pathDiscrepancy
  simp

@[simp] theorem edist_self
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (path : Set.Icc (0 : ℝ) T → Y) :
    edist path path = 0 := by
  apply le_antisymm
  · exact (edist_le_change path path (TimeChange.refl T)).trans_eq (by simp)
  · exact bot_le

/-- The identity time change shows that J1 discrepancy is bounded by the
uniform extended path discrepancy. -/
theorem edist_le_uniform
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) :
    edist first second ≤
      ⨆ t, EDist.edist (first t) (second t) := by
  exact (edist_le_change first second (TimeChange.refl T)).trans_eq (by simp)

/-- If the optimized discrepancy is zero, then for every positive tolerance
there is one time change whose time and path errors are both below that
tolerance.  This is the approximation lemma used in the separation proof;
it does not assume an optimizer exists. -/
theorem exists_change_of_edist_eq_zero
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hzero : edist first second = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ change : TimeChange T,
      timeDistortion change < ε ∧
        pathDiscrepancy first second change < ε := by
  unfold edist at hzero
  have hinf :
      (⨅ change : TimeChange T,
        max (timeDistortion change)
          (pathDiscrepancy first second change)) < ε := by
    rw [hzero]
    exact hε
  obtain ⟨change, hchange⟩ := iInf_lt_iff.mp hinf
  exact ⟨change, (max_lt_iff.mp hchange).1, (max_lt_iff.mp hchange).2⟩

/-- Pointwise form of `exists_change_of_edist_eq_zero`. -/
theorem exists_change_pointwise_of_edist_eq_zero
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hzero : edist first second = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ change : TimeChange T,
      (∀ t,
        EDist.edist
          (((change t : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ) < ε) ∧
      (∀ t, EDist.edist (first t) (second (change t)) < ε) := by
  obtain ⟨change, htime, hpath⟩ :=
    exists_change_of_edist_eq_zero first second hzero hε
  refine ⟨change, ?_, ?_⟩
  · intro t
    exact (le_iSup
      (fun s : Set.Icc (0 : ℝ) T =>
        EDist.edist
          (((change s : Set.Icc (0 : ℝ) T) : ℝ)) (s : ℝ))
      t).trans_lt htime
  · intro t
    exact (le_iSup
      (fun s : Set.Icc (0 : ℝ) T =>
        EDist.edist (first s) (second (change s)))
      t).trans_lt hpath

/-- The same zero-discrepancy approximation viewed through the inverse time
change.  This orientation is the one needed to approach a fixed physical
time from its right. -/
theorem exists_inverse_change_pointwise_of_edist_eq_zero
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hzero : edist first second = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ change : TimeChange T,
      (∀ t,
        EDist.edist
          (((change.symm t : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ) < ε) ∧
      (∀ t,
        EDist.edist (first (change.symm t)) (second t) < ε) := by
  obtain ⟨change, htime, hpath⟩ :=
    exists_change_pointwise_of_edist_eq_zero first second hzero hε
  refine ⟨change, ?_, ?_⟩
  · intro t
    have h := htime (change.symm t)
    simpa [PseudoEMetricSpace.edist_comm] using h
  · intro t
    simpa using hpath (change.symm t)

/-- Zero J1 discrepancy separates paths whenever the second path is
continuous.  This is the complete separation argument for the continuous
subspace and the base case for the càdlàg proof. -/
theorem eq_of_edist_eq_zero_of_continuous_right
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hsecond : Continuous second)
    (hzero : edist first second = 0) :
    first = second := by
  let ε : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hεpos : ∀ n, 0 < ε n := by
    intro n
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by positivity))
  choose change htime hpath using fun n =>
    exists_change_pointwise_of_edist_eq_zero
      first second hzero (hεpos n)
  have hεzero : Tendsto ε atTop (nhds 0) := by
    unfold ε
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  funext t
  have hchangeDist :
      Tendsto
        (fun n =>
          EDist.edist
            (((change n t : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ))
        atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hεzero
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall fun n => (htime n t).le)
  have hchange :
      Tendsto (fun n => change n t) atTop (nhds t) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Subtype.edist_eq] using hchangeDist
  have hpathDist :
      Tendsto
        (fun n => EDist.edist (first t) (second (change n t)))
        atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hεzero
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall fun n => (hpath n t).le)
  have htoFirst :
      Tendsto (fun n => second (change n t)) atTop (nhds (first t)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [PseudoEMetricSpace.edist_comm] using hpathDist
  have htoSecond :
      Tendsto (fun n => second (change n t)) atTop (nhds (second t)) :=
    hsecond.continuousAt.tendsto.comp hchange
  exact tendsto_nhds_unique htoFirst htoSecond

/-- Canonical sequence approaching an interval time from the right.  At
index zero it is the terminal time; thereafter it decreases to the supplied
time. -/
noncomputable def rightApproach
    {T : ℝ} (t : Set.Icc (0 : ℝ) T) (n : ℕ) :
    Set.Icc (0 : ℝ) T := by
  let gap : ℝ := T - (t : ℝ)
  let denominator : ℝ := (n : ℝ) + 1
  have hgap : 0 ≤ gap := sub_nonneg.mpr t.2.2
  have hden : 1 ≤ denominator := by
    dsimp [denominator]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hdenPos : 0 < denominator := lt_of_lt_of_le zero_lt_one hden
  have hquotientNonneg : 0 ≤ gap / denominator :=
    div_nonneg hgap hdenPos.le
  have hquotientLe : gap / denominator ≤ gap :=
    div_le_self hgap hden
  refine ⟨(t : ℝ) + gap / denominator, ?_, ?_⟩
  · exact t.2.1.trans (le_add_of_nonneg_right hquotientNonneg)
  · dsimp [gap] at hquotientLe ⊢
    linarith

@[simp] theorem rightApproach_coe
    {T : ℝ} (t : Set.Icc (0 : ℝ) T) (n : ℕ) :
    (rightApproach t n : ℝ) =
      (t : ℝ) + (T - (t : ℝ)) / ((n : ℝ) + 1) := rfl

theorem le_rightApproach
    {T : ℝ} (t : Set.Icc (0 : ℝ) T) (n : ℕ) :
    t ≤ rightApproach t n := by
  change (t : ℝ) ≤
    (t : ℝ) + (T - (t : ℝ)) / ((n : ℝ) + 1)
  exact le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr t.2.2) (by positivity))

theorem rightApproach_tendsto
    {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
    Tendsto (rightApproach t) atTop (nhds t) := by
  apply tendsto_subtype_rng.mpr
  have hinv :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
        atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [rightApproach_coe, div_eq_mul_inv] using
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul hinv)

/-- Right continuity relative to the compact physical interval. -/
def IsRightContinuous
    {T : ℝ} {Y : Type*} [TopologicalSpace Y]
    (path : Set.Icc (0 : ℝ) T → Y) : Prop :=
  ∀ t, ContinuousWithinAt path (Set.Ici t) t

/-- The left endpoint as an element of a nonempty physical interval. -/
def leftEndpoint (T : ℝ) (hT : 0 ≤ T) :
    Set.Icc (0 : ℝ) T :=
  ⟨0, le_rfl, hT⟩

/-- The right endpoint as an element of a nonempty physical interval. -/
def rightEndpoint (T : ℝ) (hT : 0 ≤ T) :
    Set.Icc (0 : ℝ) T :=
  ⟨T, hT, le_rfl⟩

@[simp] theorem TimeChange.map_leftEndpoint
    {T : ℝ} (hT : 0 ≤ T) (change : TimeChange T) :
    change (leftEndpoint T hT) = leftEndpoint T hT := by
  apply change.map_bot'
  · intro t
    exact t.2.1
  · intro t
    exact t.2.1

@[simp] theorem TimeChange.map_rightEndpoint
    {T : ℝ} (hT : 0 ≤ T) (change : TimeChange T) :
    change (rightEndpoint T hT) = rightEndpoint T hT := by
  apply change.map_top'
  · intro t
    exact t.2.2
  · intro t
    exact t.2.2

/-- Every time-change cost sees the exact mismatch at the left endpoint. -/
theorem leftEndpoint_edist_le_changeCost
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (change : TimeChange T) :
    EDist.edist (first (leftEndpoint T hT))
        (second (leftEndpoint T hT)) ≤
      max (timeDistortion change)
        (pathDiscrepancy first second change) := by
  calc
    EDist.edist (first (leftEndpoint T hT))
        (second (leftEndpoint T hT)) =
      EDist.edist (first (leftEndpoint T hT))
        (second (change (leftEndpoint T hT))) := by simp
    _ ≤ pathDiscrepancy first second change := by
      unfold pathDiscrepancy
      exact le_iSup
        (fun t : Set.Icc (0 : ℝ) T =>
          EDist.edist (first t) (second (change t)))
        (leftEndpoint T hT)
    _ ≤ max (timeDistortion change)
        (pathDiscrepancy first second change) := le_max_right _ _

/-- Every time-change cost sees the exact mismatch at the right endpoint. -/
theorem rightEndpoint_edist_le_changeCost
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (change : TimeChange T) :
    EDist.edist (first (rightEndpoint T hT))
        (second (rightEndpoint T hT)) ≤
      max (timeDistortion change)
        (pathDiscrepancy first second change) := by
  calc
    EDist.edist (first (rightEndpoint T hT))
        (second (rightEndpoint T hT)) =
      EDist.edist (first (rightEndpoint T hT))
        (second (change (rightEndpoint T hT))) := by simp
    _ ≤ pathDiscrepancy first second change := by
      unfold pathDiscrepancy
      exact le_iSup
        (fun t : Set.Icc (0 : ℝ) T =>
          EDist.edist (first t) (second (change t)))
        (rightEndpoint T hT)
    _ ≤ max (timeDistortion change)
        (pathDiscrepancy first second change) := le_max_right _ _

/-- J1 discrepancy dominates the left-endpoint mismatch. -/
theorem leftEndpoint_edist_le
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) :
    EDist.edist (first (leftEndpoint T hT))
        (second (leftEndpoint T hT)) ≤
      edist first second := by
  unfold edist
  apply le_iInf
  exact leftEndpoint_edist_le_changeCost hT first second

/-- J1 discrepancy dominates the right-endpoint mismatch. -/
theorem rightEndpoint_edist_le
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) :
    EDist.edist (first (rightEndpoint T hT))
        (second (rightEndpoint T hT)) ≤
      edist first second := by
  unfold edist
  apply le_iInf
  exact rightEndpoint_edist_le_changeCost hT first second

/-- Zero J1 discrepancy forces exact agreement at physical time zero. -/
theorem leftEndpoint_eq_of_edist_eq_zero
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hzero : edist first second = 0) :
    first (leftEndpoint T hT) = second (leftEndpoint T hT) := by
  apply edist_eq_zero.mp
  apply bot_unique
  have hle := leftEndpoint_edist_le hT first second
  rw [hzero] at hle
  exact hle

/-- Zero J1 discrepancy forces exact agreement at the terminal time. -/
theorem rightEndpoint_eq_of_edist_eq_zero
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hzero : edist first second = 0) :
    first (rightEndpoint T hT) = second (rightEndpoint T hT) := by
  apply edist_eq_zero.mp
  apply bot_unique
  have hle := rightEndpoint_edist_le hT first second
  rw [hzero] at hle
  exact hle

/-- Zero J1 discrepancy separates right-continuous paths on a compact
interval.  The proof approaches every nonterminal time from the right and
uses inverse near-identity time changes; terminal-time agreement is forced
because every order isomorphism fixes the right endpoint. -/
theorem eq_of_edist_eq_zero_of_rightContinuous
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y)
    (hfirst : IsRightContinuous first)
    (hsecond : IsRightContinuous second)
    (hzero : edist first second = 0) :
    first = second := by
  funext t
  by_cases ht : (t : ℝ) = T
  · have htEndpoint : t = rightEndpoint T hT := by
      apply Subtype.ext
      exact ht
    simpa only [htEndpoint] using
      rightEndpoint_eq_of_edist_eq_zero hT first second hzero
  · have htlt : (t : ℝ) < T := lt_of_le_of_ne t.2.2 ht
    let gap : ℕ → ℝ := fun n =>
      (T - (t : ℝ)) / ((n : ℝ) + 1)
    let ε : ℕ → ℝ≥0∞ := fun n =>
      ENNReal.ofReal (gap n / 2)
    have hgapPos : ∀ n, 0 < gap n := by
      intro n
      exact div_pos (sub_pos.mpr htlt) (by positivity)
    have hεpos : ∀ n, 0 < ε n := by
      intro n
      exact ENNReal.ofReal_pos.mpr (half_pos (hgapPos n))
    choose change htime hpath using fun n =>
      exists_inverse_change_pointwise_of_edist_eq_zero
        first second hzero (hεpos n)
    have hgapZero : Tendsto gap atTop (nhds 0) := by
      unfold gap
      have hinv :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
            atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul hinv
    have hεzero : Tendsto ε atTop (nhds 0) := by
      unfold ε
      simpa only [zero_div, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (hgapZero.div_const 2)
    let sample : ℕ → Set.Icc (0 : ℝ) T := rightApproach t
    let pulled : ℕ → Set.Icc (0 : ℝ) T := fun n =>
      (change n).symm (sample n)
    have hsample : Tendsto sample atTop (nhds t) := by
      exact rightApproach_tendsto t
    have htimeZero :
        Tendsto
          (fun n =>
            EDist.edist
              (((pulled n : Set.Icc (0 : ℝ) T) : ℝ))
              (((sample n : Set.Icc (0 : ℝ) T) : ℝ)))
          atTop (nhds 0) := by
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hεzero
        (Filter.Eventually.of_forall fun _ => bot_le)
        (Filter.Eventually.of_forall fun n => (htime n (sample n)).le)
    have hsampleDist :
        Tendsto
          (fun n =>
            EDist.edist
              (((sample n : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ))
          atTop (nhds 0) := by
      apply tendsto_iff_edist_tendsto_0.mp
      exact tendsto_subtype_rng.mp hsample
    have hpulledDist :
        Tendsto
          (fun n =>
            EDist.edist
              (((pulled n : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ))
          atTop (nhds 0) := by
      have hupper :
          Tendsto
            (fun n =>
              EDist.edist
                  (((pulled n : Set.Icc (0 : ℝ) T) : ℝ))
                  (((sample n : Set.Icc (0 : ℝ) T) : ℝ)) +
                EDist.edist
                  (((sample n : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ))
            atTop (nhds 0) := by
        simpa only [zero_add] using htimeZero.add hsampleDist
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hupper
      · exact Filter.Eventually.of_forall fun _ => bot_le
      · exact Filter.Eventually.of_forall fun n =>
          edist_triangle
            (((pulled n : Set.Icc (0 : ℝ) T) : ℝ))
            (((sample n : Set.Icc (0 : ℝ) T) : ℝ))
            (t : ℝ)
    have hpulled : Tendsto pulled atTop (nhds t) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_iff_edist_tendsto_0.mpr hpulledDist
    have hpulled_ge : ∀ n, t ≤ pulled n := by
      intro n
      have hdistENN := htime n (sample n)
      have hdist :
          dist (((pulled n : Set.Icc (0 : ℝ) T) : ℝ))
              (((sample n : Set.Icc (0 : ℝ) T) : ℝ)) <
            gap n / 2 := by
        rw [edist_dist] at hdistENN
        exact (ENNReal.ofReal_lt_ofReal_iff
          (half_pos (hgapPos n))).mp hdistENN
      by_contra hnot
      have hpulledLt : (pulled n : ℝ) < (t : ℝ) := by
        simpa only [not_le] using hnot
      have hsampleEq :
          (sample n : ℝ) = (t : ℝ) + gap n := by
        simp only [sample, rightApproach_coe, gap]
      have hpulledSample :
          (pulled n : ℝ) ≤ (sample n : ℝ) := by
        rw [hsampleEq]
        linarith [hgapPos n]
      rw [Real.dist_eq, abs_of_nonpos
        (sub_nonpos.mpr hpulledSample)] at hdist
      rw [hsampleEq] at hdist
      linarith [hgapPos n]
    have hpulledWithin :
        Tendsto pulled atTop (nhdsWithin t (Set.Ici t)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hpulled, Filter.Eventually.of_forall hpulled_ge⟩
    have hsampleWithin :
        Tendsto sample atTop (nhdsWithin t (Set.Ici t)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsample, Filter.Eventually.of_forall fun n =>
          le_rightApproach t n⟩
    have hfirstLimit :
        Tendsto (fun n => first (pulled n)) atTop (nhds (first t)) :=
      Filter.Tendsto.comp (hfirst t) hpulledWithin
    have hsecondLimit :
        Tendsto (fun n => second (sample n)) atTop (nhds (second t)) :=
      Filter.Tendsto.comp (hsecond t) hsampleWithin
    have hpathZero :
        Tendsto
          (fun n => EDist.edist
            (first (pulled n)) (second (sample n)))
          atTop (nhds 0) := by
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hεzero
        (Filter.Eventually.of_forall fun _ => bot_le)
        (Filter.Eventually.of_forall fun n => (hpath n (sample n)).le)
    have hsecondToFirst :
        Tendsto (fun n => second (sample n)) atTop (nhds (first t)) := by
      apply tendsto_iff_edist_tendsto_0.mpr
      have hfirstDist :
          Tendsto
            (fun n => EDist.edist (first (pulled n)) (first t))
            atTop (nhds 0) :=
        tendsto_iff_edist_tendsto_0.mp hfirstLimit
      have hupper :
          Tendsto
            (fun n =>
              EDist.edist (first (pulled n)) (second (sample n)) +
                EDist.edist (first (pulled n)) (first t))
            atTop (nhds 0) := by
        simpa only [zero_add] using hpathZero.add hfirstDist
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hupper
      · exact Filter.Eventually.of_forall fun _ => bot_le
      · exact Filter.Eventually.of_forall fun n => by
          calc
            EDist.edist (second (sample n)) (first t) =
                EDist.edist (first t) (second (sample n)) :=
              PseudoEMetricSpace.edist_comm _ _
            _ ≤ EDist.edist (first t) (first (pulled n)) +
                  EDist.edist (first (pulled n))
                    (second (sample n)) :=
              edist_triangle _ _ _
            _ = EDist.edist (first (pulled n)) (first t) +
                  EDist.edist (first (pulled n))
                    (second (sample n)) := by
              rw [PseudoEMetricSpace.edist_comm (first t)]
            _ = EDist.edist (first (pulled n))
                    (second (sample n)) +
                  EDist.edist (first (pulled n)) (first t) :=
              add_comm _ _
    exact tendsto_nhds_unique hsecondToFirst hsecondLimit

/-- Inverting a time change preserves its uniform time distortion. -/
theorem timeDistortion_symm
    {T : ℝ} (change : TimeChange T) :
    timeDistortion change.symm = timeDistortion change := by
  apply le_antisymm
  · unfold timeDistortion
    apply iSup_le
    intro t
    calc
      EDist.edist (((change.symm t : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ) =
          EDist.edist
            (((change (change.symm t) : Set.Icc (0 : ℝ) T) : ℝ))
            (((change.symm t : Set.Icc (0 : ℝ) T) : ℝ)) := by
              simp [PseudoEMetricSpace.edist_comm]
      _ ≤ timeDistortion change := by
        unfold timeDistortion
        exact le_iSup (fun s : Set.Icc (0 : ℝ) T =>
          EDist.edist (((change s : Set.Icc (0 : ℝ) T) : ℝ)) (s : ℝ))
          (change.symm t)
  · unfold timeDistortion
    apply iSup_le
    intro t
    calc
      EDist.edist (((change t : Set.Icc (0 : ℝ) T) : ℝ)) (t : ℝ) =
          EDist.edist
            (((change.symm (change t) : Set.Icc (0 : ℝ) T) : ℝ))
            (((change t : Set.Icc (0 : ℝ) T) : ℝ)) := by
              simp [PseudoEMetricSpace.edist_comm]
      _ ≤ timeDistortion change.symm := by
        unfold timeDistortion
        exact le_iSup (fun s : Set.Icc (0 : ℝ) T =>
          EDist.edist
            (((change.symm s : Set.Icc (0 : ℝ) T) : ℝ)) (s : ℝ))
          (change t)

/-- Reversing the two paths and inverting the time change preserves path
discrepancy. -/
theorem pathDiscrepancy_symm
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) (change : TimeChange T) :
    pathDiscrepancy second first change.symm =
      pathDiscrepancy first second change := by
  apply le_antisymm
  · unfold pathDiscrepancy
    apply iSup_le
    intro t
    calc
      EDist.edist (second t) (first (change.symm t)) =
          EDist.edist (first (change.symm t))
            (second (change (change.symm t))) := by
              simp [PseudoEMetricSpace.edist_comm]
      _ ≤ pathDiscrepancy first second change := by
        unfold pathDiscrepancy
        exact le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist (first s) (second (change s)))
          (change.symm t)
  · unfold pathDiscrepancy
    apply iSup_le
    intro t
    calc
      EDist.edist (first t) (second (change t)) =
          EDist.edist (second (change t))
            (first (change.symm (change t))) := by
              simp [PseudoEMetricSpace.edist_comm]
      _ ≤ pathDiscrepancy second first change.symm := by
        unfold pathDiscrepancy
        exact le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist (second s) (first (change.symm s)))
          (change t)

/-- Uniform time distortion is subadditive under composition. -/
theorem timeDistortion_comp
    {T : ℝ} (later earlier : TimeChange T) :
    timeDistortion (TimeChange.comp later earlier) ≤
      timeDistortion earlier + timeDistortion later := by
  unfold timeDistortion
  apply iSup_le
  intro t
  calc
    EDist.edist
        (((TimeChange.comp later earlier t : Set.Icc (0 : ℝ) T) : ℝ))
        (t : ℝ) ≤
        EDist.edist
            (((later (earlier t) : Set.Icc (0 : ℝ) T) : ℝ))
            (((earlier t : Set.Icc (0 : ℝ) T) : ℝ)) +
          EDist.edist
            (((earlier t : Set.Icc (0 : ℝ) T) : ℝ))
            (t : ℝ) := by
              simpa only [TimeChange.comp_apply] using
                edist_triangle
                  (((later (earlier t) : Set.Icc (0 : ℝ) T) : ℝ))
                  (((earlier t : Set.Icc (0 : ℝ) T) : ℝ))
                  (t : ℝ)
    _ ≤ timeDistortion later + timeDistortion earlier := by
      exact add_le_add
        (le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist
              (((later s : Set.Icc (0 : ℝ) T) : ℝ))
              (s : ℝ))
          (earlier t))
        (le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist
              (((earlier s : Set.Icc (0 : ℝ) T) : ℝ))
              (s : ℝ))
          t)
    _ = timeDistortion earlier + timeDistortion later := add_comm _ _

/-- Path mismatch is subadditive when the matching time changes are
composed. -/
theorem pathDiscrepancy_comp
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second third : Set.Icc (0 : ℝ) T → Y)
    (later earlier : TimeChange T) :
    pathDiscrepancy first third (TimeChange.comp later earlier) ≤
      pathDiscrepancy first second earlier +
        pathDiscrepancy second third later := by
  unfold pathDiscrepancy
  apply iSup_le
  intro t
  calc
    EDist.edist (first t) (third (TimeChange.comp later earlier t)) ≤
        EDist.edist (first t) (second (earlier t)) +
          EDist.edist (second (earlier t)) (third (later (earlier t))) := by
            simpa only [TimeChange.comp_apply] using
              edist_triangle
                (first t) (second (earlier t)) (third (later (earlier t)))
    _ ≤ pathDiscrepancy first second earlier +
          pathDiscrepancy second third later := by
      exact add_le_add
        (le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist (first s) (second (earlier s)))
          t)
        (le_iSup
          (fun s : Set.Icc (0 : ℝ) T =>
            EDist.edist (second s) (third (later s)))
          (earlier t))

/-- The combined time-and-space cost is subadditive under composition. -/
theorem changeCost_comp
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second third : Set.Icc (0 : ℝ) T → Y)
    (later earlier : TimeChange T) :
    max (timeDistortion (TimeChange.comp later earlier))
        (pathDiscrepancy first third (TimeChange.comp later earlier)) ≤
      max (timeDistortion earlier)
          (pathDiscrepancy first second earlier) +
        max (timeDistortion later)
          (pathDiscrepancy second third later) := by
  apply max_le
  · exact (timeDistortion_comp later earlier).trans
      (add_le_add
        (le_max_left _ _)
        (le_max_left _ _))
  · exact (pathDiscrepancy_comp first second third later earlier).trans
      (add_le_add
        (le_max_right _ _)
        (le_max_right _ _))

/-- The J1 extended discrepancy is symmetric. -/
theorem edist_comm
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Set.Icc (0 : ℝ) T → Y) :
    edist first second = edist second first := by
  apply le_antisymm
  · unfold edist
    apply le_iInf
    intro change
    refine (iInf_le _ change.symm).trans ?_
    rw [timeDistortion_symm, pathDiscrepancy_symm]
  · unfold edist
    apply le_iInf
    intro change
    refine (iInf_le _ change.symm).trans ?_
    rw [timeDistortion_symm, pathDiscrepancy_symm]

/-- The optimized J1 extended discrepancy satisfies the triangle
inequality. -/
theorem edist_triangle
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second third : Set.Icc (0 : ℝ) T → Y) :
    edist first third ≤ edist first second + edist second third := by
  unfold edist
  apply ENNReal.le_iInf_add_iInf
  intro earlier later
  exact
    (iInf_le
      (fun change : TimeChange T =>
        max (timeDistortion change)
          (pathDiscrepancy first third change))
      (TimeChange.comp later earlier)).trans
        (changeCost_comp first second third later earlier)

/-- Bundled finite-horizon paths equipped with the paper-specific J1
uniformity.  Regularity conditions such as càdlàgness are imposed by taking
subtypes of this ambient path space. -/
structure Path (T : ℝ) (Y : Type*) where
  toFun : Set.Icc (0 : ℝ) T → Y

instance {T : ℝ} {Y : Type*} : CoeFun (Path T Y)
    (fun _ => Set.Icc (0 : ℝ) T → Y) :=
  ⟨Path.toFun⟩

@[ext] theorem Path.ext
    {T : ℝ} {Y : Type*} {first second : Path T Y}
    (h : ∀ t, first t = second t) :
    first = second := by
  cases first
  cases second
  simp only [mk.injEq]
  funext t
  exact h t

/-- The ambient J1 path space carries the pseudo-extended metric generated
by the optimized discrepancy.  Separation is deliberately not asserted for
arbitrary functions; it is a separate càdlàg theorem. -/
noncomputable instance instPseudoEMetricSpacePath
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y] :
    PseudoEMetricSpace (Path T Y) :=
  PseudoEMetricSpace.ofEDist
    (fun first second => edist first.toFun second.toFun)
    (fun path => edist_self path.toFun)
    (fun first second => edist_comm first.toFun second.toFun)
    (fun first second third =>
      edist_triangle first.toFun second.toFun third.toFun)

@[simp] theorem Path.edist_eq
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Path T Y) :
    EDist.edist first second = edist first.toFun second.toFun := rfl

/-- Continuous finite-horizon paths as a subspace of the ambient J1 path
space. -/
abbrev ContinuousPath (T : ℝ) (Y : Type*) [PseudoMetricSpace Y] :=
  {path : Path T Y // Continuous path.toFun}

/-- On continuous paths the J1 pseudo-distance is separated, hence gives a
genuine extended metric without quotienting paths. -/
noncomputable instance instEMetricSpaceContinuousPath
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    EMetricSpace (ContinuousPath T Y) where
  __ := PseudoEMetricSpace.induced Subtype.val
    (instPseudoEMetricSpacePath (T := T) (Y := Y))
  eq_of_edist_eq_zero := by
    intro first second hzero
    apply Subtype.ext
    apply Path.ext
    have hzero' :
        edist first.1.toFun second.1.toFun = 0 := by
      exact hzero
    have heq :=
      eq_of_edist_eq_zero_of_continuous_right
        first.1.toFun second.1.toFun second.2 hzero'
    intro t
    exact congrFun heq t

/-- A bounded continuous path, viewed in the continuous J1 subspace. -/
def boundedContinuousFunctionToJ1
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (path : BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y) :
    ContinuousPath T Y :=
  ⟨⟨path⟩, path.continuous⟩

/-- The inclusion of the uniform bounded-continuous path space into J1 is
uniformly continuous: the identity time change bounds J1 by the uniform
distance. -/
theorem uniformContinuous_boundedContinuousFunctionToJ1
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    UniformContinuous
      (boundedContinuousFunctionToJ1 (T := T) (Y := Y)) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro first second huniform
  calc
    EDist.edist
        (boundedContinuousFunctionToJ1 first)
        (boundedContinuousFunctionToJ1 second) ≤
      ⨆ t, EDist.edist (first t) (second t) :=
        edist_le_uniform first second
    _ = EDist.edist first second :=
      BoundedContinuousFunction.edist_eq_iSup.symm
    _ < ε := huniform

/-- Every compact family for the uniform bounded-continuous topology has
compact image in the continuous J1 topology. -/
theorem IsCompact.image_boundedContinuousFunctionToJ1
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    {paths :
      Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y)}
    (hpaths : IsCompact paths) :
    IsCompact
      (boundedContinuousFunctionToJ1 (T := T) (Y := Y) '' paths) :=
  hpaths.image uniformContinuous_boundedContinuousFunctionToJ1.continuous

/-- Arzelà--Ascoli compactness transfers directly to the continuous J1
subspace.  This is the compactness input for continuous controlled paths:
compact range and equicontinuity in the uniform model produce a compact J1
family after closure. -/
theorem isCompact_j1_image_closure_of_equicontinuous
    {T : ℝ} {Y : Type*} [MetricSpace Y] [T2Space Y]
    (range : Set Y) (hrange : IsCompact range)
    (paths :
      Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y))
    (hin :
      ∀ (path : BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y)
        (t : Set.Icc (0 : ℝ) T),
        path ∈ paths → path t ∈ range)
    (hequicontinuous :
      Equicontinuous
        ((↑) :
          paths →
            Set.Icc (0 : ℝ) T → Y)) :
    IsCompact
      (boundedContinuousFunctionToJ1 (T := T) (Y := Y) ''
        closure paths) :=
  IsCompact.image_boundedContinuousFunctionToJ1
    (BoundedContinuousFunction.arzela_ascoli
      range hrange paths hin hequicontinuous)

/-- Right-continuous finite-horizon paths as a subspace of the ambient J1
path space. -/
abbrev RightContinuousPathSpace
    (T : ℝ) (Y : Type*) [PseudoMetricSpace Y] :=
  {path : Path T Y // IsRightContinuous path.toFun}

/-- The J1 discrepancy is a genuine extended metric on right-continuous
finite-horizon paths.  In particular, no separation quotient is needed for
the càdlàg empirical paths used by the stochastic model. -/
noncomputable instance instEMetricSpaceRightContinuousPathSpace
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    EMetricSpace (RightContinuousPathSpace T Y) where
  __ := PseudoEMetricSpace.induced Subtype.val
    (instPseudoEMetricSpacePath (T := T) (Y := Y))
  eq_of_edist_eq_zero := by
    intro first second hzero
    apply Subtype.ext
    apply Path.ext
    by_cases hT : 0 ≤ T
    · have hzero' :
          edist first.1.toFun second.1.toFun = 0 := by
        exact hzero
      have heq :=
        eq_of_edist_eq_zero_of_rightContinuous
          hT first.1.toFun second.1.toFun first.2 second.2 hzero'
      intro t
      exact congrFun heq t
    · intro t
      exact False.elim (hT (t.2.1.trans t.2.2))

/-- Finite left limits at every positive physical time of the compact
interval. -/
def HasLeftLimits
    {T : ℝ} {Y : Type*} [TopologicalSpace Y]
    (path : Set.Icc (0 : ℝ) T → Y) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, 0 < (t : ℝ) →
    ∃ left : Y,
      Tendsto path (nhdsWithin t (Set.Iio t)) (nhds left)

/-- Genuine càdlàg finite-horizon J1 paths.  Right continuity supplies
separation, while this additional subtype records the finite left limits
needed by the stochastic path-space LDP. -/
abbrev CadlagPathSpace
    (T : ℝ) (Y : Type*) [PseudoMetricSpace Y] :=
  {path : RightContinuousPathSpace T Y //
    HasLeftLimits path.1.toFun}

/-- The J1 extended metric restricts to the càdlàg subspace. -/
noncomputable instance instEMetricSpaceCadlagPathSpace
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    EMetricSpace (CadlagPathSpace T Y) :=
  EMetricSpace.induced Subtype.val Subtype.coe_injective
    (inferInstance : EMetricSpace (RightContinuousPathSpace T Y))

/-- The stochastic càdlàg path space is equipped with the Borel sigma
algebra generated by its J1 topology. -/
noncomputable instance instMeasurableSpaceCadlagPathSpace
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    MeasurableSpace (CadlagPathSpace T Y) :=
  borel (CadlagPathSpace T Y)

instance instBorelSpaceCadlagPathSpace
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    BorelSpace (CadlagPathSpace T Y) :=
  ⟨rfl⟩

/-- A continuous path is càdlàg.  This inclusion places the
Arzelà--Ascoli compact families in the same path space used for jump
trajectories. -/
def continuousPathToCadlag
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (path : ContinuousPath T Y) :
    CadlagPathSpace T Y := by
  refine ⟨⟨path.1, ?_⟩, ?_⟩
  · intro t
    exact path.2.continuousAt.tendsto.mono_left inf_le_left
  · intro t _ht
    refine ⟨path.1 t, ?_⟩
    exact path.2.continuousAt.tendsto.mono_left inf_le_left

@[simp] theorem continuousPathToCadlag_apply
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (path : ContinuousPath T Y)
    (t : Set.Icc (0 : ℝ) T) :
    (continuousPathToCadlag path).1.1 t = path.1 t := rfl

/-- The continuous-to-càdlàg inclusion preserves the J1 extended
distance exactly. -/
theorem edist_continuousPathToCadlag
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (first second : ContinuousPath T Y) :
    EDist.edist (continuousPathToCadlag first)
        (continuousPathToCadlag second) =
      EDist.edist first second := rfl

/-- Consequently the continuous-to-càdlàg inclusion is uniformly
continuous. -/
theorem uniformContinuous_continuousPathToCadlag
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    UniformContinuous
      (continuousPathToCadlag :
        ContinuousPath T Y → CadlagPathSpace T Y) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro first second hdist
  rwa [edist_continuousPathToCadlag] at ⊢

/-- A bounded continuous function, placed directly in the genuine
càdlàg J1 path space. -/
def boundedContinuousFunctionToCadlagJ1
    {T : ℝ} {Y : Type*} [MetricSpace Y]
    (path : BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y) :
    CadlagPathSpace T Y :=
  continuousPathToCadlag (boundedContinuousFunctionToJ1 path)

/-- The direct inclusion from uniform bounded-continuous paths into the
càdlàg J1 space is uniformly continuous. -/
theorem uniformContinuous_boundedContinuousFunctionToCadlagJ1
    {T : ℝ} {Y : Type*} [MetricSpace Y] :
    UniformContinuous
      (boundedContinuousFunctionToCadlagJ1 (T := T) (Y := Y)) :=
  uniformContinuous_continuousPathToCadlag.comp
    uniformContinuous_boundedContinuousFunctionToJ1

/-- Arzelà--Ascoli compact families are compact in the genuine càdlàg J1
space, not merely in the auxiliary continuous-path subtype. -/
theorem isCompact_cadlagJ1_image_closure_of_equicontinuous
    {T : ℝ} {Y : Type*} [MetricSpace Y] [T2Space Y]
    (range : Set Y) (hrange : IsCompact range)
    (paths :
      Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y))
    (hin :
      ∀ (path : BoundedContinuousFunction (Set.Icc (0 : ℝ) T) Y)
        (t : Set.Icc (0 : ℝ) T),
        path ∈ paths → path t ∈ range)
    (hequicontinuous :
      Equicontinuous
        ((↑) :
          paths →
            Set.Icc (0 : ℝ) T → Y)) :
    IsCompact
      (boundedContinuousFunctionToCadlagJ1
          (T := T) (Y := Y) ''
        closure paths) :=
  (BoundedContinuousFunction.arzela_ascoli
      range hrange paths hin hequicontinuous).image
    uniformContinuous_boundedContinuousFunctionToCadlagJ1.continuous

/-- Evaluation at physical time zero on the right-continuous J1 path
space. -/
def evalLeft
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y] :
    RightContinuousPathSpace T Y → Y :=
  fun path => path.1 (leftEndpoint T hT)

/-- Evaluation at the terminal physical time on the right-continuous J1
path space. -/
def evalRight
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [PseudoMetricSpace Y] :
    RightContinuousPathSpace T Y → Y :=
  fun path => path.1 (rightEndpoint T hT)

/-- Evaluation at physical time zero on the genuine càdlàg J1 space. -/
def evalLeftCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    CadlagPathSpace T Y → Y :=
  fun path => evalLeft hT path.1

/-- Evaluation at the terminal physical time on the genuine càdlàg J1
space. -/
def evalRightCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    CadlagPathSpace T Y → Y :=
  fun path => evalRight hT path.1

/-- Endpoint evaluation at time zero is uniformly continuous in J1. -/
theorem uniformContinuous_evalLeft
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    UniformContinuous (evalLeft (Y := Y) hT) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro first second hpath
  exact (leftEndpoint_edist_le hT first.1.toFun second.1.toFun).trans_lt
    hpath

/-- Endpoint evaluation at the terminal time is uniformly continuous in
J1. -/
theorem uniformContinuous_evalRight
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    UniformContinuous (evalRight (Y := Y) hT) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro first second hpath
  exact (rightEndpoint_edist_le hT first.1.toFun second.1.toFun).trans_lt
    hpath

/-- Initial-time evaluation remains uniformly continuous after restriction
to càdlàg paths. -/
theorem uniformContinuous_evalLeftCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    UniformContinuous (evalLeftCadlag (Y := Y) hT) :=
  (uniformContinuous_evalLeft hT).comp uniformContinuous_subtype_val

/-- Terminal-time evaluation remains uniformly continuous after restriction
to càdlàg paths. -/
theorem uniformContinuous_evalRightCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y] :
    UniformContinuous (evalRightCadlag (Y := Y) hT) :=
  (uniformContinuous_evalRight hT).comp uniformContinuous_subtype_val

/-- Initial-time evaluation is measurable for the J1 Borel sigma
algebra. -/
theorem measurable_evalLeftCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (evalLeftCadlag (Y := Y) hT) :=
  (uniformContinuous_evalLeftCadlag hT).continuous.measurable

/-- Terminal-time evaluation is measurable for the J1 Borel sigma
algebra. -/
theorem measurable_evalRightCadlag
    {T : ℝ} (hT : 0 ≤ T)
    {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (evalRightCadlag (Y := Y) hT) :=
  (uniformContinuous_evalRightCadlag hT).continuous.measurable

/-- Restriction of a real-time right-continuous path to a compact physical
interval. -/
def restrictRightContinuousPath
    {Y : Type*} [TopologicalSpace Y]
    (T : ℝ) (path : Renewal.RightContinuousPath Y) :
    Path T Y :=
  ⟨fun t => path.1 (t : ℝ)⟩

@[simp] theorem restrictRightContinuousPath_apply
    {Y : Type*} [TopologicalSpace Y]
    (T : ℝ) (path : Renewal.RightContinuousPath Y)
    (t : Set.Icc (0 : ℝ) T) :
    restrictRightContinuousPath T path t = path.1 (t : ℝ) := rfl

/-- Restriction preserves the right-continuity property used by the J1
separation theorem. -/
theorem isRightContinuous_restrictRightContinuousPath
    {Y : Type*} [TopologicalSpace Y]
    (T : ℝ) (path : Renewal.RightContinuousPath Y) :
    IsRightContinuous (restrictRightContinuousPath T path).toFun := by
  intro t
  have hmap :
      Set.MapsTo (fun s : Set.Icc (0 : ℝ) T => (s : ℝ))
        (Set.Ici t) (Set.Ici (t : ℝ)) := by
    intro s hs
    exact hs
  exact (path.2 (t : ℝ)).comp
    continuous_subtype_val.continuousWithinAt hmap

/-- A right-continuous real-time path as a point of the genuine compact-
horizon J1 extended metric space. -/
def rightContinuousPathToJ1
    {Y : Type*} [PseudoMetricSpace Y]
    (T : ℝ) (path : Renewal.RightContinuousPath Y) :
    RightContinuousPathSpace T Y :=
  ⟨restrictRightContinuousPath T path,
    isRightContinuous_restrictRightContinuousPath T path⟩

@[simp] theorem rightContinuousPathToJ1_apply
    {Y : Type*} [PseudoMetricSpace Y]
    (T : ℝ) (path : Renewal.RightContinuousPath Y)
    (t : Set.Icc (0 : ℝ) T) :
    (rightContinuousPathToJ1 T path).1 t = path.1 (t : ℝ) := rfl

/-- Restriction of a real-time càdlàg path to the compact-horizon càdlàg J1
space. -/
def cadlagOnNonnegativePathToJ1
    {Y : Type*} [PseudoMetricSpace Y]
    (T : ℝ) (path : Renewal.CadlagOnNonnegativePath Y) :
    CadlagPathSpace T Y := by
  refine ⟨rightContinuousPathToJ1 T path.1, ?_⟩
  intro t ht
  obtain ⟨left, hleft⟩ := path.2 (t : ℝ) ht
  refine ⟨left, ?_⟩
  apply hleft.comp
  rw [tendsto_nhdsWithin_iff]
  refine ⟨continuous_subtype_val.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hs

@[simp] theorem cadlagOnNonnegativePathToJ1_apply
    {Y : Type*} [PseudoMetricSpace Y]
    (T : ℝ) (path : Renewal.CadlagOnNonnegativePath Y)
    (t : Set.Icc (0 : ℝ) T) :
    (cadlagOnNonnegativePathToJ1 T path).1.1 t =
      path.1.1 (t : ℝ) := rfl

/-- The separated ambient J1 path space.  Mathlib's separation quotient
identifies exactly the zero-discrepancy paths and supplies a genuine
extended metric space before the stronger càdlàg separation theorem is
available. -/
abbrev SeparatedPath (T : ℝ) (Y : Type*) [PseudoMetricSpace Y] :=
  SeparationQuotient (Path T Y)

/-- Canonical map from an ambient path to the separated J1 space. -/
def Path.toSeparated
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y] :
    Path T Y → SeparatedPath T Y :=
  SeparationQuotient.mk

@[simp] theorem Path.edist_toSeparated
    {T : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (first second : Path T Y) :
    EDist.edist first.toSeparated second.toSeparated =
      edist first.toFun second.toFun := by
  unfold Path.toSeparated
  rw [SeparationQuotient.edist_mk]
  rfl

end

end SkorokhodJ1
end Renewal
