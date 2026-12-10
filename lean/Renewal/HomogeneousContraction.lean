import Renewal.NormalizedIncidence

/-!
# Sharp homogeneous contraction criteria

This file formalizes the finite Perron--Frobenius calculation behind the
homogeneous common/excess and reset-aware thresholds.  A positive coordinate
metric with margin `β` is represented by a positive weight vector whose
influence in every coordinate is at most `-β` times that coordinate's
weight.
-/

open scoped BigOperators
open Finset

namespace Renewal
namespace HomogeneousContraction

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

open NormalizedIncidence

/-- Coordinate influence of `a H Hᵀ - b D` on a positive metric weight. -/
noncomputable def coordinateInfluence
    (H : Finset (Finset V)) (a b : ℝ) (weight : V → ℝ) (v : V) : ℝ :=
  a * (∑ e ∈ H, if v ∈ e then ∑ u ∈ e, weight u else 0) -
    b * (degree H v : ℝ) * weight v

/-- A positive weighted coordinate metric contracts with margin `β`. -/
def AdmissibleMargin
    (H : Finset (Finset V)) (a b β : ℝ) : Prop :=
  ∃ weight : V → ℝ, (∀ v, 0 < weight v) ∧
    ∀ v, coordinateInfluence H a b weight v ≤ -β * weight v

/-- Existence of some strictly contracting positive coordinate metric. -/
def HasPositiveMetricContraction
    (H : Finset (Finset V)) (a b : ℝ) : Prop :=
  ∃ β > 0, AdmissibleMargin H a b β

/-- Optimal positive-weight coordinate margin. -/
noncomputable def optimalMargin
    (H : Finset (Finset V)) (a b : ℝ) : ℝ :=
  sSup {β : ℝ | AdmissibleMargin H a b β}

/-- Negativity of the symmetric homogeneous influence operator, written in
quadratic-form language.  For the real symmetric matrix `a HHᵀ-bD` this is
equivalent to negativity of its spectral abscissa. -/
def HomogeneousQuadraticNegative
    (H : Finset (Finset V)) (a b : ℝ) : Prop :=
  ∀ z : V → ℝ, z ≠ 0 →
    a * ∑ e ∈ H, (∑ v ∈ e, z v) ^ 2 -
      b * ∑ v, (degree H v : ℝ) * (z v) ^ 2 < 0

omit [Nonempty V] in
private theorem sum_incidence_action
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m) (weight : V → ℝ) :
    (∑ v, ∑ e ∈ H, if v ∈ e then ∑ u ∈ e, weight u else 0) =
      (m : ℝ) * ∑ v, (degree H v : ℝ) * weight v := by
  calc
    (∑ v, ∑ e ∈ H, if v ∈ e then ∑ u ∈ e, weight u else 0) =
        ∑ e ∈ H, ∑ v, if v ∈ e then ∑ u ∈ e, weight u else 0 := by
          rw [sum_comm]
    _ = ∑ e ∈ H, (e.card : ℝ) * ∑ u ∈ e, weight u := by
          apply sum_congr rfl
          intro e he
          rw [← sum_filter]
          simp
    _ = (m : ℝ) * ∑ e ∈ H, ∑ u ∈ e, weight u := by
          calc
            _ = ∑ e ∈ H, (m : ℝ) * ∑ u ∈ e, weight u := by
              apply sum_congr rfl
              intro e he
              rw [huniform e he]
            _ = _ := by rw [mul_sum]
    _ = (m : ℝ) * ∑ v, (degree H v : ℝ) * weight v := by
          rw [incidence_double_count]

omit [Nonempty V] in
theorem sum_coordinateInfluence
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (a b : ℝ) (weight : V → ℝ) :
    (∑ v, coordinateInfluence H a b weight v) =
      ((m : ℝ) * a - b) *
        ∑ v, (degree H v : ℝ) * weight v := by
  unfold coordinateInfluence
  rw [sum_sub_distrib]
  change
    (∑ v, a * ∑ e ∈ H,
      if v ∈ e then ∑ u ∈ e, weight u else 0) -
      ∑ v, b * (degree H v : ℝ) * weight v = _
  rw [← mul_sum]
  simp_rw [mul_assoc b]
  rw [← mul_sum, sum_incidence_action H m huniform]
  ring

private theorem weightedDegreeSum_pos
    (H : Finset (Finset V))
    (hdegree : ∀ v, 0 < degree H v)
    (weight : V → ℝ) (hweight : ∀ v, 0 < weight v) :
    0 < ∑ v, (degree H v : ℝ) * weight v := by
  exact sum_pos (fun v _ => mul_pos (by exact_mod_cast hdegree v) (hweight v))
    univ_nonempty

omit [Fintype V] [Nonempty V] in
private theorem constant_influence
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m) (a b : ℝ) (v : V) :
    coordinateInfluence H a b (fun _ => 1) v =
      -((b - (m : ℝ) * a) * (degree H v : ℝ)) := by
  have hinner :
      (∑ e ∈ H, if v ∈ e then ∑ _u ∈ e, (1 : ℝ) else 0) =
        (m : ℝ) * (degree H v : ℝ) := by
    calc
      _ = ∑ e ∈ H.filter (fun e => v ∈ e), (e.card : ℝ) := by
        rw [← sum_filter]
        simp
      _ = ∑ _e ∈ H.filter (fun e => v ∈ e), (m : ℝ) := by
        apply sum_congr rfl
        intro e he
        have heH : e ∈ H := (mem_filter.mp he).1
        rw [huniform e heH]
      _ = (m : ℝ) * (degree H v : ℝ) := by
        simp [degree, mul_comm]
  unfold coordinateInfluence
  let S : ℝ :=
    ∑ e ∈ H, if v ∈ e then ∑ _u ∈ e, (1 : ℝ) else 0
  have hS : S = (m : ℝ) * (degree H v : ℝ) := hinner
  change a * S - b * (degree H v : ℝ) * 1 =
    -((b - (m : ℝ) * a) * (degree H v : ℝ))
  rw [hS]
  ring

/-- Exact positive-weight criterion for a homogeneous uniform incidence
operator. -/
theorem hasPositiveMetricContraction_iff
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hdegree : ∀ v, 0 < degree H v)
    (a b : ℝ) :
    HasPositiveMetricContraction H a b ↔ (m : ℝ) * a < b := by
  constructor
  · rintro ⟨β, hβ, weight, hweight, hcontract⟩
    have hsum :=
      sum_le_sum fun v (_hv : v ∈ univ) => hcontract v
    rw [sum_coordinateInfluence H m huniform] at hsum
    have hright :
        (∑ v, -β * weight v) = -β * ∑ v, weight v := by
      rw [mul_sum]
    rw [hright] at hsum
    have hweightSum : 0 < ∑ v, weight v :=
      sum_pos (fun v _ => hweight v) univ_nonempty
    have hdegreeSum :=
      weightedDegreeSum_pos H hdegree weight hweight
    by_contra hnot
    have hcoef : 0 ≤ (m : ℝ) * a - b := sub_nonneg.mpr (le_of_not_gt hnot)
    have hleft : 0 ≤ ((m : ℝ) * a - b) *
        ∑ v, (degree H v : ℝ) * weight v :=
      mul_nonneg hcoef hdegreeSum.le
    have hright : -β * ∑ v, weight v < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hweightSum
    linarith
  · intro hgap
    let β := b - (m : ℝ) * a
    have hβ : 0 < β := sub_pos.mpr hgap
    refine ⟨β, hβ, fun _ => 1, fun _ => zero_lt_one, ?_⟩
    intro v
    rw [constant_influence H m huniform]
    have hdeg : (1 : ℝ) ≤ degree H v := by
      exact_mod_cast hdegree v
    dsimp [β]
    nlinarith

/-- Exact spectral-sign criterion for the symmetric homogeneous influence
operator. -/
theorem homogeneousQuadraticNegative_iff
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hdegree : ∀ v, 0 < degree H v)
    (a b : ℝ) (ha : 0 ≤ a) :
    HomogeneousQuadraticNegative H a b ↔ (m : ℝ) * a < b := by
  constructor
  · intro hnegative
    have hone : (fun _ : V => (1 : ℝ)) ≠ 0 := by
      intro hzero
      let v : V := Classical.choice inferInstance
      have := congrFun hzero v
      simp at this
    have h := hnegative (fun _ => 1) hone
    have hdegreeSum : 0 < ∑ v, (degree H v : ℝ) := by
      exact sum_pos (fun v _ => by exact_mod_cast hdegree v) univ_nonempty
    have hincidence :
        (∑ e ∈ H, (∑ v ∈ e, (1 : ℝ)) ^ 2) =
          (m : ℝ) * ∑ v, (degree H v : ℝ) := by
      calc
        _ = ∑ e ∈ H, (m : ℝ) ^ 2 := by
          apply sum_congr rfl
          intro e he
          rw [show (∑ _v ∈ e, (1 : ℝ)) = (e.card : ℝ) by simp]
          rw [huniform e he]
        _ = (H.card : ℝ) * (m : ℝ) ^ 2 := by simp
        _ = (m : ℝ) * ∑ v, (degree H v : ℝ) := by
          have hdouble := incidence_double_count H (fun _ : V => (1 : ℝ))
          simp only [mul_one] at hdouble
          have hcards :
              (∑ e ∈ H, (e.card : ℝ)) = (H.card : ℝ) * (m : ℝ) := by
            calc
              _ = ∑ _e ∈ H, (m : ℝ) := by
                apply sum_congr rfl
                intro e he
                rw [huniform e he]
              _ = _ := by simp
          have hdegreeCards :
              (∑ v, (degree H v : ℝ)) =
                ∑ e ∈ H, (e.card : ℝ) := by
            simpa using hdouble.symm
          rw [hdegreeCards, hcards]
          ring
    simp only [one_pow, mul_one] at h
    rw [hincidence] at h
    nlinarith
  · intro hgap z hz
    have hquad := incidenceQuadratic_le H m huniform z
    have hdegreePositive :
        0 < ∑ v, (degree H v : ℝ) * (z v) ^ 2 := by
      have hexists : ∃ v, z v ≠ 0 := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact hz (funext hall)
      obtain ⟨v, hv⟩ := hexists
      apply sum_pos'
      · intro u _
        exact mul_nonneg (by positivity) (sq_nonneg _)
      · exact ⟨v, mem_univ v,
          mul_pos (by exact_mod_cast hdegree v) (sq_pos_of_ne_zero hv)⟩
    have hscaled := mul_le_mul_of_nonneg_left hquad ha
    unfold incidenceQuadratic degreeQuadratic at hscaled
    nlinarith

/-- The positive-weight, spectral-sign, and explicit contrast criteria are
all equivalent. -/
theorem homogeneous_three_way_criterion
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hdegree : ∀ v, 0 < degree H v)
    (a b : ℝ) (ha : 0 ≤ a) :
    HasPositiveMetricContraction H a b ↔
      HomogeneousQuadraticNegative H a b ∧ (m : ℝ) * a < b := by
  rw [hasPositiveMetricContraction_iff H m huniform hdegree,
    homogeneousQuadraticNegative_iff H m huniform hdegree a b ha]
  tauto

/-- The uniform metric gives the manuscript's degree-floor margin. -/
theorem optimalMargin_ge_degreeFloor
    (H : Finset (Finset V)) (m dmin : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hdegree : ∀ v, dmin ≤ degree H v)
    (a b : ℝ) (hgap : (m : ℝ) * a ≤ b) :
    (dmin : ℝ) * (b - (m : ℝ) * a) ≤ optimalMargin H a b := by
  apply le_csSup
  · refine ⟨(b - (m : ℝ) * a) * (H.card : ℝ), ?_⟩
    rintro β ⟨weight, hweight, hcontract⟩
    have hsum :=
      sum_le_sum fun v (_hv : v ∈ univ) => hcontract v
    rw [sum_coordinateInfluence H m huniform] at hsum
    have hright :
        (∑ v, -β * weight v) = -β * ∑ v, weight v := by
      rw [mul_sum]
    rw [hright] at hsum
    have hweightSum : 0 < ∑ v, weight v :=
      sum_pos (fun v _ => hweight v) univ_nonempty
    have hdegreeBound :
        ∑ v, (degree H v : ℝ) * weight v ≤
          (H.card : ℝ) * ∑ v, weight v := by
      rw [mul_sum]
      apply sum_le_sum
      intro v _hv
      have hd : (degree H v : ℝ) ≤ H.card := by
        have hcard :
            (H.filter fun e => v ∈ e).card ≤ H.card :=
          card_le_card (filter_subset _ _)
        exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hd (hweight v).le
    have hgapNonneg : 0 ≤ b - (m : ℝ) * a := sub_nonneg.mpr hgap
    have hraw :
        β * (∑ v, weight v) ≤
          (b - (m : ℝ) * a) *
            ∑ v, (degree H v : ℝ) * weight v := by
      nlinarith
    have hraw' :
        β * (∑ v, weight v) ≤
          ((b - (m : ℝ) * a) * (H.card : ℝ)) *
            ∑ v, weight v := by
      calc
        _ ≤ (b - (m : ℝ) * a) *
            ∑ v, (degree H v : ℝ) * weight v := hraw
        _ ≤ (b - (m : ℝ) * a) *
            ((H.card : ℝ) * ∑ v, weight v) :=
          mul_le_mul_of_nonneg_left hdegreeBound hgapNonneg
        _ = _ := by ring
    nlinarith
  · refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
    intro v
    rw [constant_influence H m huniform]
    have hdeg : (dmin : ℝ) ≤ degree H v := by exact_mod_cast hdegree v
    have hgapNonneg : 0 ≤ b - (m : ℝ) * a := sub_nonneg.mpr hgap
    nlinarith

/-- On a regular uniform block, the optimal positive-coordinate margin is
exactly `D (b-ma)`. -/
theorem optimalMargin_eq_regular
    (H : Finset (Finset V)) (m D : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hregular : ∀ v, degree H v = D)
    (a b : ℝ) :
    optimalMargin H a b = (D : ℝ) * (b - (m : ℝ) * a) := by
  have hmem :
      (D : ℝ) * (b - (m : ℝ) * a) ∈
        {β : ℝ | AdmissibleMargin H a b β} := by
    refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
    intro v
    rw [constant_influence H m huniform, hregular]
    simp [mul_comm]
  have hupper :
      ∀ β ∈ {β : ℝ | AdmissibleMargin H a b β},
        β ≤ (D : ℝ) * (b - (m : ℝ) * a) := by
    rintro β ⟨weight, hweight, hcontract⟩
    have hsum := sum_le_sum fun v (_hv : v ∈ univ) => hcontract v
    rw [sum_coordinateInfluence H m huniform] at hsum
    simp_rw [hregular] at hsum
    have hright :
        (∑ v, -β * weight v) = -β * ∑ v, weight v := by
      rw [mul_sum]
    rw [hright] at hsum
    have hweightSum : 0 < ∑ v, weight v :=
      sum_pos (fun v _ => hweight v) univ_nonempty
    have hleft :
        ((m : ℝ) * a - b) *
            (∑ v, (D : ℝ) * weight v) =
          -(D : ℝ) * (b - (m : ℝ) * a) * ∑ v, weight v := by
      rw [← mul_sum]
      ring
    rw [hleft] at hsum
    nlinarith
  apply le_antisymm
  · exact csSup_le ⟨_, hmem⟩ hupper
  · exact le_csSup ⟨_, hupper⟩ hmem

/-- Manuscript common/excess specialization, including the degree-floor and
regular-block optimal margins. -/
theorem sharp_homogeneous_block
    (H : Finset (Finset V)) (m dmin D : ℕ)
    (huniform : ∀ e ∈ H, e.card = m)
    (hdegree : ∀ v, dmin ≤ degree H v)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (c hminus hplus ell : ℝ)
    (hc : 0 < c) :
    (HasPositiveMetricContraction H
        (c * ell * hplus ^ (m - 1)) (c * hminus ^ m) ↔
      hminus ^ m > (m : ℝ) * ell * hplus ^ (m - 1)) ∧
    (hminus ^ m > (m : ℝ) * ell * hplus ^ (m - 1) →
      c * (dmin : ℝ) *
        (hminus ^ m - (m : ℝ) * ell * hplus ^ (m - 1)) ≤
      optimalMargin H
        (c * ell * hplus ^ (m - 1)) (c * hminus ^ m)) ∧
    ((∀ v, degree H v = D) →
      optimalMargin H
          (c * ell * hplus ^ (m - 1)) (c * hminus ^ m) =
        c * (D : ℝ) *
          (hminus ^ m - (m : ℝ) * ell * hplus ^ (m - 1))) := by
  have hcriterion :=
    hasPositiveMetricContraction_iff H m huniform hNoIsolated
      (c * ell * hplus ^ (m - 1)) (c * hminus ^ m)
  constructor
  · rw [hcriterion]
    constructor <;> intro h
    · have h' :
          c * ((m : ℝ) * ell * hplus ^ (m - 1)) <
            c * hminus ^ m := by
        convert h using 1
        all_goals ring
      exact lt_of_mul_lt_mul_left h' hc.le
    · have h' := mul_lt_mul_of_pos_left h hc
      convert h' using 1
      all_goals ring
  constructor
  · intro hgap
    have h :=
      optimalMargin_ge_degreeFloor H m dmin huniform hdegree
        (c * ell * hplus ^ (m - 1)) (c * hminus ^ m)
        (by
          have h' := mul_le_mul_of_nonneg_left hgap.le hc.le
          convert h' using 1
          all_goals ring)
    convert h using 1
    all_goals ring
  · intro hregular
    rw [optimalMargin_eq_regular H m D huniform hregular]
    ring

/-- Reset-aware homogeneous specialization.  The diagonal reset term changes
`m ell` into `(m-1) ell + chi`. -/
theorem sharper_homogeneous_threshold
    (H : Finset (Finset V)) (m D : ℕ)
    (hm : 0 < m)
    (huniform : ∀ e ∈ H, e.card = m)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (hregular : ∀ v, degree H v = D)
    (c hminus hplus ell chi : ℝ) (hc : 0 < c) :
    let a := c * ell * hplus ^ (m - 1)
    let b := c * (hminus ^ m - (chi - ell) * hplus ^ (m - 1))
    (HasPositiveMetricContraction H a b ↔
      hminus ^ m >
        (((m - 1 : ℕ) : ℝ) * ell + chi) * hplus ^ (m - 1)) ∧
    optimalMargin H a b =
      c * (D : ℝ) *
        (hminus ^ m -
          (((m - 1 : ℕ) : ℝ) * ell + chi) * hplus ^ (m - 1)) := by
  dsimp
  have hcriterion :=
    hasPositiveMetricContraction_iff H m huniform hNoIsolated
      (c * ell * hplus ^ (m - 1))
      (c * (hminus ^ m - (chi - ell) * hplus ^ (m - 1)))
  constructor
  · rw [hcriterion]
    have hmCast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')]
      norm_num
    rw [hmCast]
    constructor <;> intro h
    · have h' :
          c * ((((m - 1 : ℕ) : ℝ) * ell + chi) *
              hplus ^ (m - 1)) <
            c * hminus ^ m := by
        nlinarith
      exact lt_of_mul_lt_mul_left h' hc.le
    · have h' := mul_lt_mul_of_pos_left h hc
      nlinarith
  · rw [optimalMargin_eq_regular H m D huniform hregular]
    have hmCast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')]
      norm_num
    rw [hmCast]
    ring

/-- Full reset-aware homogeneous theorem, including recovery of the old
common/excess threshold at `chi = ell` and strict improvement when
`chi < ell`. -/
theorem sharper_homogeneous_threshold_full
    (H : Finset (Finset V)) (m D : ℕ)
    (hm : 0 < m)
    (huniform : ∀ e ∈ H, e.card = m)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (hregular : ∀ v, degree H v = D)
    (c hminus hplus ell chi : ℝ) (hc : 0 < c) (hhplus : 0 < hplus) :
    let a := c * ell * hplus ^ (m - 1)
    let b := c * (hminus ^ m - (chi - ell) * hplus ^ (m - 1))
    let improved :=
      (((m - 1 : ℕ) : ℝ) * ell + chi) * hplus ^ (m - 1)
    let old := (m : ℝ) * ell * hplus ^ (m - 1)
    (HasPositiveMetricContraction H a b ↔ hminus ^ m > improved) ∧
      (optimalMargin H a b =
        c * (D : ℝ) * (hminus ^ m - improved)) ∧
      (((((m - 1 : ℕ) : ℝ) * ell + ell) *
          hplus ^ (m - 1) = old) ∧
        (chi < ell → improved < old)) := by
  dsimp
  have hbase := sharper_homogeneous_threshold H m D hm huniform hNoIsolated
    hregular c hminus hplus ell chi hc
  refine ⟨hbase.1, hbase.2, ?_, ?_⟩
  · have hmCast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')]
      norm_num
    rw [hmCast]
    ring
  · intro hchi
    have hpow : 0 < hplus ^ (m - 1) := pow_pos hhplus _
    have hmCast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')]
      norm_num
    rw [hmCast]
    nlinarith

end HomogeneousContraction
end Renewal
