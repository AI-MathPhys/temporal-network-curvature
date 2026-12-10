import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.Variance
import Renewal.CausalConeMoments

/-!
# Fixed-time law of the linear batch-birth process

A one-particle Yule population at time `t` is shifted geometric with success
parameter `exp (-γ t)`.  This file derives its first two moments directly
from Mathlib's geometric measure and binomial-geometric series identities.
It is the distributional input for constructing the batch-birth domination
used by the causal-cone estimate.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.BatchBirthLaw

noncomputable section

theorem one_sub_unitInterval_nonneg (p : Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - (p : ℝ) := by
  exact sub_nonneg.mpr p.property.2

theorem one_sub_unitInterval_lt_one
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    1 - (p : ℝ) < 1 := by
  linarith

theorem norm_one_sub_unitInterval_lt_one
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    ‖1 - (p : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_unitInterval_nonneg p)]
  exact one_sub_unitInterval_lt_one p hp

theorem two_mul_choose_add_two_real (n : ℕ) :
    2 * ((n + 2).choose 2 : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega,
        show (2 : ℕ) = 1 + 1 by omega, Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
      push_cast at ih ⊢
      nlinarith

/-- Mean of a shifted geometric random variable on `{1,2,...}`. -/
theorem integral_nat_succ_geometricMeasure
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    (∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure p) =
      1 / (p : ℝ) := by
  rw [integral_geometricMeasure (ne_of_gt hp)]
  simp only [smul_eq_mul]
  let r : ℝ := 1 - (p : ℝ)
  have hr : ‖r‖ < 1 := norm_one_sub_unitInterval_lt_one p hp
  have hsum :=
    tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  calc
    (∑' n : ℕ, (r ^ n * (p : ℝ)) * ((n + 1 : ℕ) : ℝ)) =
        ∑' n : ℕ,
          (p : ℝ) * (((n + 1).choose 1 : ℝ) * r ^ n) := by
      apply tsum_congr
      intro n
      simp
      ring
    _ = (p : ℝ) * ∑' n : ℕ, ((n + 1).choose 1 : ℝ) * r ^ n :=
      tsum_mul_left
    _ = (p : ℝ) * (1 / (1 - r) ^ (1 + 1)) := by rw [hsum]
    _ = 1 / (p : ℝ) := by
      dsimp [r]
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp
      field_simp [hpne]
      ring

/-- Second moment of a shifted geometric random variable. -/
theorem integral_nat_succ_sq_geometricMeasure
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    (∫ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) ∂geometricMeasure p) =
      (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [integral_geometricMeasure (ne_of_gt hp)]
  simp only [smul_eq_mul]
  let r : ℝ := 1 - (p : ℝ)
  have hr : ‖r‖ < 1 := norm_one_sub_unitInterval_lt_one p hp
  have hsum₁ :=
    tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  have hsum₂ :=
    tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
  have hsummable₁ :=
    summable_choose_mul_geometric_of_norm_lt_one
      (R := ℝ) 1 hr
  have hsummable₂ :=
    summable_choose_mul_geometric_of_norm_lt_one
      (R := ℝ) 2 hr
  calc
    (∑' n : ℕ, (r ^ n * (p : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)) =
        ∑' n : ℕ, (p : ℝ) *
          ((2 * ((n + 2).choose 2 : ℝ) -
            ((n + 1).choose 1 : ℝ)) * r ^ n) := by
      apply tsum_congr
      intro n
      have hchooseReal :
          (((n + 1 : ℕ) : ℝ) ^ 2) + ((n + 1 : ℕ) : ℝ) =
            2 * ((n + 2).choose 2 : ℝ) := by
        rw [two_mul_choose_add_two_real]
        push_cast
        ring
      rw [show (((n + 1 : ℕ) : ℝ) ^ 2) =
          2 * ((n + 2).choose 2 : ℝ) -
            ((n + 1).choose 1 : ℝ) by
        simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
        push_cast at hchooseReal
        exact eq_sub_of_add_eq hchooseReal]
      ring
    _ = (p : ℝ) *
          ∑' n : ℕ,
            (2 * ((n + 2).choose 2 : ℝ) -
              ((n + 1).choose 1 : ℝ)) * r ^ n :=
      tsum_mul_left
    _ = (p : ℝ) *
        (2 * (1 / (1 - r) ^ (2 + 1)) -
          (1 / (1 - r) ^ (1 + 1))) := by
      congr 1
      rw [show (fun n : ℕ =>
          (2 * ((n + 2).choose 2 : ℝ) -
            ((n + 1).choose 1 : ℝ)) * r ^ n) =
          (fun n : ℕ => 2 * (((n + 2).choose 2 : ℝ) * r ^ n) -
            (((n + 1).choose 1 : ℝ) * r ^ n)) by
          funext n
          ring]
      rw [(hsummable₂.mul_left 2).tsum_sub hsummable₁,
        tsum_mul_left, hsum₂, hsum₁]
    _ = (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
      dsimp [r]
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp
      field_simp [hpne]
      ring

/-- The shifted-geometric Yule population has the standard variance. -/
theorem shiftedGeometric_variance
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    (∫ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) ∂geometricMeasure p) -
        (∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure p) ^ 2 =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [integral_nat_succ_sq_geometricMeasure p hp,
    integral_nat_succ_geometricMeasure p hp]
  field_simp
  ring

theorem integrable_nat_succ_sq_geometricMeasure
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    Integrable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2))
      (geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff (ne_of_gt hp)]
  let r : ℝ := 1 - (p : ℝ)
  have hr : ‖r‖ < 1 := norm_one_sub_unitInterval_lt_one p hp
  have hsummable₁ :=
    summable_choose_mul_geometric_of_norm_lt_one
      (R := ℝ) 1 hr
  have hsummable₂ :=
    summable_choose_mul_geometric_of_norm_lt_one
      (R := ℝ) 2 hr
  have hpoly :
      Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2) * r ^ n) := by
    convert (hsummable₂.mul_left 2).sub hsummable₁ using 1
    funext n
    have hchoose :
        (((n + 1 : ℕ) : ℝ) ^ 2) =
          2 * ((n + 2).choose 2 : ℝ) -
            ((n + 1).choose 1 : ℝ) := by
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      have hbase := two_mul_choose_add_two_real n
      push_cast at hbase
      nlinarith
    rw [hchoose]
    ring
  convert hpoly.mul_left (p : ℝ) using 1
  funext n
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

theorem memLp_two_nat_succ_geometricMeasure
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    MemLp (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) 2
      (geometricMeasure p) := by
  apply (memLp_two_iff_integrable_sq
    (measurable_of_countable _).aestronglyMeasurable).2
  exact integrable_nat_succ_sq_geometricMeasure p hp

theorem variance_nat_succ_geometricMeasure
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    variance (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
        (geometricMeasure p) =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_two_nat_succ_geometricMeasure p hp)]
  simpa only [Pi.pow_apply] using shiftedGeometric_variance p hp

/-- Product law of `d` independent one-particle Yule populations. -/
noncomputable def yulePopulationLaw
    (p : Set.Icc (0 : ℝ) 1) (d : ℕ) :
    Measure (Fin d → ℕ) :=
  Measure.pi fun _ : Fin d => geometricMeasure p

/-- Total population, with every shifted-geometric coordinate taking values
in `{1,2,...}`. -/
def yulePopulation {d : ℕ} (sample : Fin d → ℕ) : ℝ :=
  ∑ i : Fin d, ((sample i + 1 : ℕ) : ℝ)

theorem yulePopulation_memLp_two
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) (d : ℕ) :
    MemLp (yulePopulation : (Fin d → ℕ) → ℝ) 2
      (yulePopulationLaw p d) := by
  unfold yulePopulation yulePopulationLaw
  have hsum : MemLp
      (∑ i ∈ Finset.univ, fun sample : Fin d → ℕ =>
        ((sample i + 1 : ℕ) : ℝ)) 2
      (Measure.pi fun _ : Fin d => geometricMeasure p) := by
    apply memLp_finsetSum' Finset.univ
    intro i _hi
    exact (memLp_two_nat_succ_geometricMeasure p hp).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d => geometricMeasure p) i)
  have heq :
      (fun sample : Fin d → ℕ =>
        ∑ i : Fin d, ((sample i + 1 : ℕ) : ℝ)) =
      (∑ i ∈ Finset.univ, fun sample : Fin d → ℕ =>
        ((sample i + 1 : ℕ) : ℝ)) := by
    funext sample
    simp
  rw [heq]
  exact hsum

theorem integral_yulePopulation
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) (d : ℕ) :
    (∫ sample, yulePopulation sample ∂yulePopulationLaw p d) =
      (d : ℝ) / (p : ℝ) := by
  unfold yulePopulation yulePopulationLaw
  rw [integral_finsetSum Finset.univ]
  · have hcoordinate (i : Fin d) :
        (∫ sample : Fin d → ℕ, ((sample i + 1 : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin d => geometricMeasure p)) =
          1 / (p : ℝ) := by
      rw [integral_comp_eval
        (μ := fun _ : Fin d => geometricMeasure p)
        (measurable_of_countable
          (fun n : ℕ => ((n + 1 : ℕ) : ℝ))).aestronglyMeasurable]
      exact integral_nat_succ_geometricMeasure p hp
    simp_rw [hcoordinate]
    simp [div_eq_mul_inv]
  · intro i _hi
    have hbase :=
      (memLp_two_nat_succ_geometricMeasure p hp).integrable one_le_two
    have hcomp :=
      (measurePreserving_eval
        (fun _ : Fin d => geometricMeasure p) i).integrable_comp_of_integrable
          hbase
    simpa [Function.comp_def] using hcomp

theorem variance_yulePopulation
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) (d : ℕ) :
    variance (yulePopulation : (Fin d → ℕ) → ℝ)
        (yulePopulationLaw p d) =
      (d : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) := by
  unfold yulePopulation yulePopulationLaw
  have hvar := variance_sum_pi
    (μ := fun _ : Fin d => geometricMeasure p)
    (X := fun _ : Fin d => fun n : ℕ => ((n + 1 : ℕ) : ℝ))
    (fun _ => memLp_two_nat_succ_geometricMeasure p hp)
  simp_rw [variance_nat_succ_geometricMeasure p hp] at hvar
  have heq :
      (fun sample : Fin d → ℕ =>
        ∑ i : Fin d, ((sample i + 1 : ℕ) : ℝ)) =
      (∑ i : Fin d, fun sample : Fin d → ℕ =>
        ((sample i + 1 : ℕ) : ℝ)) := by
    funext sample
    simp
  rw [heq]
  simpa only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using hvar

theorem yulePopulationLaw_isProbability
    (p : Set.Icc (0 : ℝ) 1) (d : ℕ) :
    IsProbabilityMeasure (yulePopulationLaw p d) := by
  unfold yulePopulationLaw
  infer_instance

theorem integral_yulePopulation_sq
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) (d : ℕ) :
    (∫ sample, yulePopulation sample ^ 2 ∂yulePopulationLaw p d) =
      ((d : ℝ) ^ 2 + (d : ℝ) * (1 - (p : ℝ))) /
        (p : ℝ) ^ 2 := by
  letI : IsProbabilityMeasure (yulePopulationLaw p d) :=
    yulePopulationLaw_isProbability p d
  have hmem := yulePopulation_memLp_two p hp d
  have hvar := variance_eq_sub hmem
  rw [variance_yulePopulation p hp d,
    integral_yulePopulation p hp d] at hvar
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp
  have hidentity :
      (∫ sample, yulePopulation sample ^ 2 ∂yulePopulationLaw p d) -
          ((d : ℝ) / (p : ℝ)) ^ 2 =
        (d : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) := by
    simpa only [Pi.pow_apply] using hvar.symm
  calc
    (∫ sample, yulePopulation sample ^ 2 ∂yulePopulationLaw p d) =
        (d : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) +
          ((d : ℝ) / (p : ℝ)) ^ 2 := by linarith
    _ = ((d : ℝ) ^ 2 + (d : ℝ) * (1 - (p : ℝ))) /
          (p : ℝ) ^ 2 := by
      field_simp [hpne]
      ring

/-- Success parameter `exp (-γ t)` of the fixed-time Yule law. -/
noncomputable def yuleSuccessParameter
    (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-(γ * t)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ ht))⟩

@[simp] theorem yuleSuccessParameter_coe
    (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (yuleSuccessParameter γ t hγ ht : ℝ) =
      Real.exp (-(γ * t)) := rfl

theorem yuleSuccessParameter_pos
    (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 < (yuleSuccessParameter γ t hγ ht : ℝ) :=
  Real.exp_pos _

/-- Batch-birth population `Z=qY`, where `Y` is the sum of `d`
independent one-particle Yule populations. -/
def batchBirthPopulation {d : ℕ} (q : ℝ) (sample : Fin d → ℕ) : ℝ :=
  q * yulePopulation sample

/-- The concrete fixed-time law used for the manuscript's dominating
batch-birth process. -/
noncomputable def batchBirthLaw
    (d : ℕ) (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Measure (Fin d → ℕ) :=
  yulePopulationLaw (yuleSuccessParameter γ t hγ ht) d

theorem batchBirthLaw_isProbability
    (d : ℕ) (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (batchBirthLaw d γ t hγ ht) := by
  unfold batchBirthLaw
  exact yulePopulationLaw_isProbability _ _

theorem batchBirthPopulation_memLp_two
    (d : ℕ) (q γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    MemLp (batchBirthPopulation q : (Fin d → ℕ) → ℝ) 2
      (batchBirthLaw d γ t hγ ht) := by
  unfold batchBirthPopulation batchBirthLaw
  exact (yulePopulation_memLp_two
    (yuleSuccessParameter γ t hγ ht)
    (yuleSuccessParameter_pos γ t hγ ht) d).const_mul q

theorem integral_batchBirthPopulation
    (d : ℕ) (q γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ sample, batchBirthPopulation q sample
        ∂batchBirthLaw d γ t hγ ht) =
      CausalConeMoments.firstMoment ((d : ℝ) * q) γ t := by
  unfold batchBirthPopulation batchBirthLaw
  rw [integral_const_mul,
    integral_yulePopulation (yuleSuccessParameter γ t hγ ht)
      (yuleSuccessParameter_pos γ t hγ ht) d]
  unfold CausalConeMoments.firstMoment
  simp only [yuleSuccessParameter_coe]
  rw [Real.exp_neg]
  have hexp : Real.exp (γ * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

theorem integral_batchBirthPopulation_sq
    (d : ℕ) (q γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ sample, batchBirthPopulation q sample ^ 2
        ∂batchBirthLaw d γ t hγ ht) =
      CausalConeMoments.secondMoment ((d : ℝ) * q) q γ t := by
  have hsq :
      (fun sample : Fin d → ℕ => batchBirthPopulation q sample ^ 2) =
        fun sample => q ^ 2 * yulePopulation sample ^ 2 := by
    funext sample
    unfold batchBirthPopulation
    ring
  rw [hsq, integral_const_mul]
  unfold batchBirthLaw
  rw [integral_yulePopulation_sq
    (yuleSuccessParameter γ t hγ ht)
    (yuleSuccessParameter_pos γ t hγ ht) d]
  unfold CausalConeMoments.secondMoment
  simp only [yuleSuccessParameter_coe]
  let x := γ * t
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-x) = (Real.exp x)⁻¹ by
    simpa using Real.exp_neg x]
  rw [show Real.exp (2 * γ * t) = (Real.exp x) ^ 2 by
    rw [show 2 * γ * t = x + x by
      dsimp [x]
      ring, Real.exp_add, pow_two]]
  field_simp [hexp]

/-- The concrete batch-birth law supplies exactly the moment data consumed
by the causal-cone coupling transfer theorem. -/
theorem batchBirth_exact_moment_package
    (d : ℕ) (q γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (batchBirthLaw d γ t hγ ht) ∧
      MemLp (batchBirthPopulation q : (Fin d → ℕ) → ℝ) 2
        (batchBirthLaw d γ t hγ ht) ∧
      (∫ sample, batchBirthPopulation q sample
          ∂batchBirthLaw d γ t hγ ht) =
        CausalConeMoments.firstMoment ((d : ℝ) * q) γ t ∧
      (∫ sample, batchBirthPopulation q sample ^ 2
          ∂batchBirthLaw d γ t hγ ht) =
        CausalConeMoments.secondMoment ((d : ℝ) * q) q γ t := by
  exact ⟨batchBirthLaw_isProbability d γ t hγ ht,
    batchBirthPopulation_memLp_two d q γ t hγ ht,
    integral_batchBirthPopulation d q γ t hγ ht,
    integral_batchBirthPopulation_sq d q γ t hγ ht⟩

end

end Renewal.BatchBirthLaw
