import Renewal.EmbeddedChain

/-!
# Finite Dobrushin perturbation theory

An exact finite-state proof of contraction in total variation and the
invariant-law perturbation estimate.
-/

open scoped BigOperators

namespace Renewal
namespace FiniteDobrushin

variable {State : Type*} [Fintype State]

/-- A probability vector on a finite state space. -/
structure Law (State : Type*) [Fintype State] where
  weight : State → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

/-- Finite total-variation distance, with the probability convention
`TV = 1/2 * L¹`. -/
noncomputable def tv (p q : Law State) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |p.weight x - q.weight x|

/-- Push a finite law through a finite Markov kernel. -/
noncomputable def push (p : Law State) (K : EmbeddedChain.Kernel State) :
    Law State where
  weight y := ∑ x, p.weight x * K.weight x y
  nonneg y := Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) (K.nonneg x y)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, K.row_sum, mul_one]
    exact p.total

theorem tv_nonneg (p q : Law State) : 0 ≤ tv p q := by
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem tv_symm (p q : Law State) : tv p q = tv q p := by
  unfold tv
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm _ _

theorem tv_triangle (p q r : Law State) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have := abs_add_le (p.weight x - q.weight x) (q.weight x - r.weight x)
  convert this using 1
  ring_nf

theorem tv_eq_zero_iff (p q : Law State) : tv p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsum : ∑ x, |p.weight x - q.weight x| = 0 := by
      unfold tv at h
      linarith
    have hx : ∀ x, p.weight x = q.weight x := by
      intro x
      have hterm : |p.weight x - q.weight x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum x
          (Finset.mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp hterm)
    cases p
    cases q
    congr
    funext x
    exact hx x
  · intro h
    subst q
    simp [tv]

private theorem abs_sub_eq_add_sub_two_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- The mass outside the pointwise overlap is exactly total variation. -/
theorem one_sub_overlap_eq_tv (p q : Law State) :
    1 - ∑ x, min (p.weight x) (q.weight x) = tv p q := by
  unfold tv
  simp_rw [abs_sub_eq_add_sub_two_min]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.total, q.total]
  simp_rw [show ∀ x, 2 * min (p.weight x) (q.weight x) =
    min (p.weight x) (q.weight x) * 2 by intro x; ring]
  rw [← Finset.sum_mul]
  ring_nf

/-- Convex mixtures of rows cannot be farther apart than the largest pair
of rows. -/
theorem push_tv_le_row_bound
    (K : EmbeddedChain.Kernel State) (p q : Law State) (r : ℝ)
    (hrow : ∀ x z,
      (1 / 2 : ℝ) * ∑ y, |K.weight x y - K.weight z y| ≤ r) :
    tv (push p K) (push q K) ≤ r := by
  classical
  have hdiff (y : State) :
      (push p K).weight y - (push q K).weight y =
        ∑ x, ∑ z, p.weight x * q.weight z *
          (K.weight x y - K.weight z y) := by
    simp only [push]
    have hfirst :
        (∑ x, ∑ z, p.weight x * q.weight z * K.weight x y) =
          ∑ x, p.weight x * K.weight x y := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        ∑ z, p.weight x * q.weight z * K.weight x y =
            ∑ z, q.weight z * (p.weight x * K.weight x y) := by
              apply Finset.sum_congr rfl
              intro z _
              ring
        _ = _ := by rw [← Finset.sum_mul, q.total, one_mul]
    have hsecond :
        (∑ x, ∑ z, p.weight x * q.weight z * K.weight z y) =
          ∑ z, q.weight z * K.weight z y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      calc
        ∑ x, p.weight x * q.weight z * K.weight z y =
            ∑ x, p.weight x * (q.weight z * K.weight z y) := by
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]
    rw [← hfirst, ← hsecond]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  unfold tv
  simp_rw [hdiff]
  calc
    (1 / 2 : ℝ) * ∑ y, |∑ x, ∑ z, p.weight x * q.weight z *
        (K.weight x y - K.weight z y)| ≤
      (1 / 2 : ℝ) * ∑ y, ∑ x, ∑ z,
        p.weight x * q.weight z * |K.weight x y - K.weight z y| := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro y _
          calc
            |∑ x, ∑ z, p.weight x * q.weight z *
                (K.weight x y - K.weight z y)| ≤
              ∑ x, |∑ z, p.weight x * q.weight z *
                (K.weight x y - K.weight z y)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x, ∑ z, |p.weight x * q.weight z *
                (K.weight x y - K.weight z y)| := by
                  apply Finset.sum_le_sum
                  intro x _
                  exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x, ∑ z, p.weight x * q.weight z *
                |K.weight x y - K.weight z y| := by
                  apply Finset.sum_congr rfl
                  intro x _
                  apply Finset.sum_congr rfl
                  intro z _
                  rw [abs_mul, abs_mul, abs_of_nonneg (p.nonneg x),
                    abs_of_nonneg (q.nonneg z)]
    _ = ∑ x, ∑ z, p.weight x * q.weight z *
        ((1 / 2 : ℝ) * ∑ y, |K.weight x y - K.weight z y|) := by
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.mul_sum]
          ring
    _ ≤ ∑ x, ∑ z, p.weight x * q.weight z * r := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left (hrow x z)
            (mul_nonneg (p.nonneg x) (q.nonneg z))
    _ = r := by
      calc
        ∑ x, ∑ z, p.weight x * q.weight z * r =
            ∑ x, p.weight x * r := by
              apply Finset.sum_congr rfl
              intro x _
              calc
                ∑ z, p.weight x * q.weight z * r =
                    ∑ z, q.weight z * (p.weight x * r) := by
                      apply Finset.sum_congr rfl
                      intro z _
                      ring
                _ = p.weight x * r := by
                      rw [← Finset.sum_mul, q.total, one_mul]
        _ = r := by rw [← Finset.sum_mul, p.total, one_mul]

/-- Dobrushin's row coefficient contracts arbitrary probability laws by the
same factor. -/
theorem push_tv_contraction
    (K : EmbeddedChain.Kernel State) (p q : Law State) (r : ℝ)
    (hrow : ∀ x z,
      (1 / 2 : ℝ) * ∑ y, |K.weight x y - K.weight z y| ≤ r) :
    tv (push p K) (push q K) ≤ r * tv p q := by
  classical
  let overlap : State → ℝ := fun x ↦ min (p.weight x) (q.weight x)
  let t := tv p q
  by_cases ht : t = 0
  · have hpq := (tv_eq_zero_iff p q).mp ht
    subst q
    simp [tv]
  · have htpos : 0 < t := lt_of_le_of_ne (tv_nonneg p q) (Ne.symm ht)
    let pRes : Law State :=
      { weight := fun x ↦ (p.weight x - overlap x) / t
        nonneg := fun x ↦ div_nonneg (sub_nonneg.mpr (min_le_left _ _)) htpos.le
        total := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
          have hoverlap : 1 - ∑ x, overlap x = t := by
            simpa [overlap, t] using one_sub_overlap_eq_tv p q
          rw [p.total]
          exact (div_eq_one_iff_eq ht).2 hoverlap }
    let qRes : Law State :=
      { weight := fun x ↦ (q.weight x - overlap x) / t
        nonneg := fun x ↦ div_nonneg (sub_nonneg.mpr (min_le_right _ _)) htpos.le
        total := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
          have hoverlap : 1 - ∑ x, overlap x = t := by
            simpa [overlap, t] using one_sub_overlap_eq_tv p q
          rw [q.total]
          exact (div_eq_one_iff_eq ht).2 hoverlap }
    have hpushDiff (y : State) :
        (push p K).weight y - (push q K).weight y =
          t * ((push pRes K).weight y - (push qRes K).weight y) := by
      simp only [push, pRes, qRes]
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      field_simp [ht]
      ring
    have hscale : tv (push p K) (push q K) =
        t * tv (push pRes K) (push qRes K) := by
      unfold tv
      simp_rw [hpushDiff, abs_mul, abs_of_pos htpos]
      rw [← Finset.mul_sum]
      ring
    rw [hscale]
    simpa [t, mul_comm] using mul_le_mul_of_nonneg_left
      (push_tv_le_row_bound K pRes qRes r hrow) htpos.le

/-- A uniform rowwise kernel defect transfers to every input law. -/
theorem push_tv_kernel_defect
    (K L : EmbeddedChain.Kernel State) (p : Law State) (delta : ℝ)
    (hdefect : ∀ x,
      (1 / 2 : ℝ) * ∑ y, |K.weight x y - L.weight x y| ≤ delta) :
    tv (push p K) (push p L) ≤ delta := by
  classical
  unfold tv
  simp only [push]
  have hdiff (y : State) :
      (∑ x, p.weight x * K.weight x y) -
        (∑ x, p.weight x * L.weight x y) =
      ∑ x, p.weight x * (K.weight x y - L.weight x y) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [hdiff]
  calc
    (1 / 2 : ℝ) * ∑ y, |∑ x, p.weight x *
        (K.weight x y - L.weight x y)| ≤
      (1 / 2 : ℝ) * ∑ y, ∑ x, p.weight x *
        |K.weight x y - L.weight x y| := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro y _
          calc
            |∑ x, p.weight x * (K.weight x y - L.weight x y)| ≤
                ∑ x, |p.weight x * (K.weight x y - L.weight x y)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x, p.weight x * |K.weight x y - L.weight x y| := by
              apply Finset.sum_congr rfl
              intro x _
              rw [abs_mul, abs_of_nonneg (p.nonneg x)]
    _ = ∑ x, p.weight x *
        ((1 / 2 : ℝ) * ∑ y, |K.weight x y - L.weight x y|) := by
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]
          ring
    _ ≤ ∑ x, p.weight x * delta := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hdefect x) (p.nonneg x)
    _ = delta := by rw [← Finset.sum_mul, p.total, one_mul]

/-- Kernel composition on finite laws. -/
noncomputable def iterate (p : Law State) (K : EmbeddedChain.Kernel State) :
    ℕ → Law State
  | 0 => p
  | n + 1 => push (iterate p K n) K

/-- Exact finite-state Dobrushin perturbation theorem, including invariant
laws. -/
theorem dobrushin_transfer
    (K Kstar : EmbeddedChain.Kernel State) (mu nu pi piStar : Law State)
    (delta r : ℝ) (hdelta : 0 ≤ delta) (hr : 0 ≤ r) (hrOne : r < 1)
    (hdefect : ∀ x,
      (1 / 2 : ℝ) * ∑ y, |K.weight x y - Kstar.weight x y| ≤ delta)
    (hrow : ∀ x z,
      (1 / 2 : ℝ) * ∑ y, |Kstar.weight x y - Kstar.weight z y| ≤ r)
    (hpi : push pi K = pi) (hpiStar : push piStar Kstar = piStar) :
    (∀ k, tv (iterate mu K k) (iterate nu Kstar k) ≤
      r ^ k * tv mu nu + delta * (1 - r ^ k) / (1 - r)) ∧
      tv pi piStar ≤ delta / (1 - r) := by
  have _hdelta := hdelta
  have hden : 0 < 1 - r := sub_pos.mpr hrOne
  have honeStep (p q : Law State) :
      tv (push p K) (push q Kstar) ≤ delta + r * tv p q := by
    calc
      tv (push p K) (push q Kstar) ≤
          tv (push p K) (push p Kstar) +
            tv (push p Kstar) (push q Kstar) := tv_triangle _ _ _
      _ ≤ delta + r * tv p q := add_le_add
        (push_tv_kernel_defect K Kstar p delta hdefect)
        (push_tv_contraction Kstar p q r hrow)
  constructor
  · intro k
    induction k with
    | zero => simp [iterate]
    | succ k ih =>
      have hstep := honeStep (iterate mu K k) (iterate nu Kstar k)
      have hmul := mul_le_mul_of_nonneg_left ih hr
      calc
        tv (iterate mu K (k + 1)) (iterate nu Kstar (k + 1)) =
            tv (push (iterate mu K k) K)
              (push (iterate nu Kstar k) Kstar) := rfl
        _ ≤ delta + r * tv (iterate mu K k) (iterate nu Kstar k) := hstep
        _ ≤ delta + r *
            (r ^ k * tv mu nu + delta * (1 - r ^ k) / (1 - r)) :=
          by linarith
        _ = r ^ (k + 1) * tv mu nu +
            delta * (1 - r ^ (k + 1)) / (1 - r) := by
              field_simp [hden.ne']
              ring
  · have hstep := honeStep pi piStar
    rw [hpi, hpiStar] at hstep
    apply (le_div_iff₀ hden).2
    nlinarith

end FiniteDobrushin
end Renewal
