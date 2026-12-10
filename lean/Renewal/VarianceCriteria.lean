import Renewal.ResidualMemory
import Mathlib.Tactic.FieldSimp

/-!
# Finite second-moment self-averaging criteria

Finite probability-space versions of the overlap-corrected and reinforced
inverse-participation calculations from the manuscript.
-/

open scoped BigOperators

namespace Renewal.VarianceCriteria

open Renewal.ResidualMemory

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def weightedVariance (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  finiteCovariance p X X

theorem finiteExpectation_sum (p : Ω → ℝ) (X : ι → Ω → ℝ) :
    finiteExpectation p (fun ω => ∑ i, X i ω) =
      ∑ i, finiteExpectation p (X i) := by
  simp only [finiteExpectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem finiteExpectation_const_mul (p : Ω → ℝ) (X : Ω → ℝ) (a : ℝ) :
    finiteExpectation p (fun ω => a * X ω) = a * finiteExpectation p X := by
  unfold finiteExpectation
  calc
    (∑ ω, p ω * (a * X ω)) = ∑ ω, a * (p ω * X ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = a * ∑ ω, p ω * X ω := by rw [Finset.mul_sum]

theorem finiteCovariance_sum (p : Ω → ℝ) (X Y : ι → Ω → ℝ) :
    finiteCovariance p (fun ω => ∑ i, X i ω) (fun ω => ∑ j, Y j ω) =
      ∑ i, ∑ j, finiteCovariance p (X i) (Y j) := by
  have hproduct :
      finiteExpectation p (fun ω => (∑ i, X i ω) * ∑ j, Y j ω) =
        ∑ i, ∑ j, finiteExpectation p (fun ω => X i ω * Y j ω) := by
    calc
      _ = finiteExpectation p (fun ω => ∑ i, ∑ j, X i ω * Y j ω) := by
        congr 1
        funext ω
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i, finiteExpectation p (fun ω => ∑ j, X i ω * Y j ω) :=
        finiteExpectation_sum p _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact finiteExpectation_sum p _
  rw [finiteCovariance, hproduct, finiteExpectation_sum, finiteExpectation_sum]
  calc
    (∑ i, ∑ j, finiteExpectation p (fun ω => X i ω * Y j ω)) -
        (∑ i, finiteExpectation p (X i)) * ∑ j, finiteExpectation p (Y j) =
      (∑ i, ∑ j, finiteExpectation p (fun ω => X i ω * Y j ω)) -
        ∑ i, ∑ j, finiteExpectation p (X i) * finiteExpectation p (Y j) := by
          rw [Finset.sum_mul]
          apply congrArg (fun z => _ - z)
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, finiteCovariance p (X i) (Y j) := by
      simp only [finiteCovariance, Finset.sum_sub_distrib]

theorem finiteCovariance_const_mul (p : Ω → ℝ) (X Y : Ω → ℝ) (a b : ℝ) :
    finiteCovariance p (fun ω => a * X ω) (fun ω => b * Y ω) =
      a * b * finiteCovariance p X Y := by
  rw [finiteCovariance, finiteExpectation_const_mul,
    finiteExpectation_const_mul]
  have hprod : finiteExpectation p (fun ω => (a * X ω) * (b * Y ω)) =
      a * b * finiteExpectation p (fun ω => X ω * Y ω) := by
    rw [show (fun ω => (a * X ω) * (b * Y ω)) =
      (fun ω => (a * b) * (X ω * Y ω)) by funext ω; ring]
    exact finiteExpectation_const_mul p _ _
  rw [hprod]
  unfold finiteCovariance
  ring

theorem weightedVariance_normalized_sum (p : Ω → ℝ) (X : ι → Ω → ℝ)
    (scale : ℝ) :
    weightedVariance p (fun ω => scale * ∑ i, X i ω) =
      scale ^ 2 * ∑ i, ∑ j, finiteCovariance p (X i) (X j) := by
  rw [weightedVariance, finiteCovariance_const_mul, finiteCovariance_sum]
  ring

noncomputable def overlapAverage (d : ℕ) (overlap : Fin d → Fin d → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, overlap i j) /
    ((d : ℝ) * ((d : ℝ) - 1))

/-- The manuscript's overlap-corrected second-moment estimate on a finite
probability space. -/
theorem overlap_corrected_second_moment {d : ℕ} (hd : 2 ≤ d)
    (p : Ω → ℝ) (R : Fin d → Ω → ℝ) (barR vR rho : ℝ)
    (overlap : Fin d → Fin d → ℝ)
    (hdiag : ∀ i, finiteCovariance p (R i) (R i) = vR)
    (hoff : ∀ i j, i ≠ j →
      finiteCovariance p (R i) (R j) ≤ rho * vR * overlap i j) :
    weightedVariance p (fun ω => (∑ i, R i ω) / ((d : ℝ) * barR)) ≤
      vR / ((d : ℝ) * barR ^ 2) *
        (1 + rho * ((d : ℝ) - 1) * overlapAverage d overlap) := by
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hd1R : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hrow : ∀ i,
      (∑ j, finiteCovariance p (R i) (R j)) ≤
        vR + ∑ j ∈ Finset.univ.erase i, rho * vR * overlap i j := by
    intro i
    calc
      _ = finiteCovariance p (R i) (R i) +
          ∑ j ∈ Finset.univ.erase i, finiteCovariance p (R i) (R j) := by
            rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      _ ≤ vR + ∑ j ∈ Finset.univ.erase i, rho * vR * overlap i j := by
        apply add_le_add (le_of_eq (hdiag i))
        exact Finset.sum_le_sum fun j hj =>
          hoff i j (Finset.ne_of_mem_erase hj).symm
  have hsum :
      (∑ i, ∑ j, finiteCovariance p (R i) (R j)) ≤
        (d : ℝ) * vR + rho * vR *
          (∑ i, ∑ j ∈ Finset.univ.erase i, overlap i j) := by
    calc
      _ ≤ ∑ i, (vR + ∑ j ∈ Finset.univ.erase i, rho * vR * overlap i j) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← Finset.mul_sum]
  rw [show (fun ω => (∑ i, R i ω) / ((d : ℝ) * barR)) =
      (fun ω => (1 / ((d : ℝ) * barR)) * ∑ i, R i ω) by
        funext ω; ring]
  rw [weightedVariance_normalized_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  unfold overlapAverage
  field_simp
  exact le_rfl

noncomputable def inverseParticipation (w : ι → ℝ) : ℝ :=
  (∑ i, w i ^ 2)⁻¹

theorem weightedVariance_weighted_sum (p : Ω → ℝ) (R : ι → Ω → ℝ)
    (w : ι → ℝ) (barR : ℝ) :
    weightedVariance p (fun ω => (∑ i, w i * R i ω) / barR) =
      (1 / barR) ^ 2 *
        ∑ i, ∑ j, w i * w j * finiteCovariance p (R i) (R j) := by
  rw [show (fun ω => (∑ i, w i * R i ω) / barR) =
      (fun ω => (1 / barR) * ∑ i, (w i * R i ω)) by funext ω; ring]
  rw [weightedVariance_normalized_sum]
  apply congrArg (fun z => (1 / barR) ^ 2 * z)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteCovariance_const_mul]

/-- Weighted diagonal/overlap bound underlying the reinforced
inverse-participation criterion. -/
theorem reinforced_overlap_second_moment [DecidableEq ι]
    (p : Ω → ℝ) (R : ι → Ω → ℝ)
    (w : ι → ℝ) (barR vR rho : ℝ) (overlap : ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hdiag : ∀ i, finiteCovariance p (R i) (R i) = vR)
    (hoff : ∀ i j, i ≠ j →
      finiteCovariance p (R i) (R j) ≤ rho * vR * overlap i j) :
    weightedVariance p (fun ω => (∑ i, w i * R i ω) / barR) ≤
      (1 / barR) ^ 2 *
        (vR * ∑ i, w i ^ 2 + rho * vR *
          ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * overlap i j) := by
  rw [weightedVariance_weighted_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hrow : ∀ i,
      (∑ j, w i * w j * finiteCovariance p (R i) (R j)) ≤
        vR * w i ^ 2 +
          ∑ j ∈ Finset.univ.erase i,
            rho * vR * (w i * w j * overlap i j) := by
    intro i
    calc
      _ = w i * w i * finiteCovariance p (R i) (R i) +
          ∑ j ∈ Finset.univ.erase i,
            w i * w j * finiteCovariance p (R i) (R j) := by
              rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      _ ≤ vR * w i ^ 2 +
          ∑ j ∈ Finset.univ.erase i,
            rho * vR * (w i * w j * overlap i j) := by
        apply add_le_add
        · rw [hdiag i]
          exact le_of_eq (by ring)
        · exact Finset.sum_le_sum fun j hj => by
            have hc := hoff i j (Finset.ne_of_mem_erase hj).symm
            calc
              w i * w j * finiteCovariance p (R i) (R j) ≤
                  w i * w j * (rho * vR * overlap i j) :=
                mul_le_mul_of_nonneg_left hc (mul_nonneg (hw i) (hw j))
              _ = rho * vR * (w i * w j * overlap i j) := by ring
  calc
    _ ≤ ∑ i, (vR * w i ^ 2 +
        ∑ j ∈ Finset.univ.erase i,
          rho * vR * (w i * w j * overlap i j)) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]

/-- Under independence, the reinforced variance is exactly the reciprocal
inverse-participation law from the manuscript. -/
theorem reinforced_inverse_participation_independent [DecidableEq ι]
    (p : Ω → ℝ)
    (R : ι → Ω → ℝ) (w : ι → ℝ) (barR vR : ℝ)
    (hbarR : barR ≠ 0) (hsq : ∑ i, w i ^ 2 ≠ 0)
    (hdiag : ∀ i, finiteCovariance p (R i) (R i) = vR)
    (hindep : ∀ i j, i ≠ j → finiteCovariance p (R i) (R j) = 0) :
    weightedVariance p (fun ω => (∑ i, w i * R i ω) / barR) =
      vR / (barR ^ 2 * inverseParticipation w) := by
  rw [weightedVariance_weighted_sum]
  have hsum :
      (∑ i, ∑ j, w i * w j * finiteCovariance p (R i) (R j)) =
        vR * ∑ i, w i ^ 2 := by
    calc
      _ = ∑ i, vR * w i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag i]
        have hoffzero :
            (∑ j ∈ Finset.univ.erase i,
              w i * w j * finiteCovariance p (R i) (R j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hindep i j (Finset.ne_of_mem_erase hj).symm, mul_zero]
        rw [hoffzero, zero_add]
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hsum]
  unfold inverseParticipation
  field_simp [hbarR, hsq]

end Renewal.VarianceCriteria
