import Renewal.Collision
import Renewal.SparsePreservation

/-!
# Complete-hypergraph preservation algebra

The aggregate-to-target ratio is a product of three factors.  This module
proves the exact finite error estimate before any probabilistic limit is
taken.
-/

open scoped BigOperators
open Filter Topology MeasureTheory

namespace Renewal.CompletePreservation

/-- The finite-size factor `A_{N,m}/(m-1)!`, written with `k = m-1`. -/
noncomputable def completeNormalization (N k : ℕ) : ℝ :=
  (N : ℝ) ^ k / ((Nat.choose (N - 1) k : ℝ) * (k.factorial : ℝ))

def normalizationErrorConstant (k : ℕ) : ℝ :=
  ((2 * k ^ 2) ^ (k + 1) : ℕ)

def completeErrorConstant (k : ℕ) : ℝ :=
  3 * normalizationErrorConstant k + 2 * Nat.choose k 2 + k + 4

/-- Aggregate-to-focal ratio obtained by summing the complete kernel over all
incident hyperedges, with `k = m-1` partner vertices. -/
noncomputable def incidentCompleteRatio
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (partner : ι → ℝ) (focal : ℝ) (k : ℕ) : ℝ :=
  (((Fintype.card ι + 1 : ℕ) : ℝ) ^ k / Nat.choose (Fintype.card ι) k) *
    Renewal.Collision.elementarySymmetric partner k /
      (focal + ∑ i, partner i) ^ k

theorem elementarySymmetric_div
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (s : ℝ) (k : ℕ) :
    Renewal.Collision.elementarySymmetric (fun i => x i / s) k =
      Renewal.Collision.elementarySymmetric x k / s ^ k := by
  classical
  unfold Renewal.Collision.elementarySymmetric
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_powersetCard] at ht
  rw [Finset.prod_div_distrib, Finset.prod_const, ht.2]

/-- Exact identification of the incident-hyperedge sum with the three factors
used in `complete_ratio_manuscript_bound`. -/
theorem incidentCompleteRatio_eq_normalized
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (partner : ι → ℝ) (focal : ℝ) (k : ℕ)
    (hkCard : k ≤ Fintype.card ι)
    (hPartnerSum : ∑ i, partner i ≠ 0)
    (hTotal : focal + ∑ i, partner i ≠ 0) :
    incidentCompleteRatio partner focal k =
      completeNormalization (Fintype.card ι + 1) k *
        Renewal.Collision.distinctMass
          (fun i => partner i / ∑ j, partner j) k *
        (1 - focal / (focal + ∑ i, partner i)) ^ k := by
  let s : ℝ := ∑ i, partner i
  let total : ℝ := focal + s
  have hOneSub : 1 - focal / total = s / total := by
    dsimp only [total, s]
    field_simp
    ring
  have hChoose : ((Nat.choose (Fintype.card ι) k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hkCard
  have hFactorial : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hTotal' : ∑ i, partner i + focal ≠ 0 := by
    simpa [add_comm] using hTotal
  rw [hOneSub, Renewal.Collision.distinctMass, elementarySymmetric_div]
  unfold incidentCompleteRatio completeNormalization
  dsimp only [s, total]
  rw [show Fintype.card ι + 1 - 1 = Fintype.card ι by omega]
  push_cast
  field_simp [hChoose, hFactorial, hPartnerSum, hTotal, hTotal']
  have hratio : (focal + ∑ i, partner i) ^ k *
      ((∑ i, partner i) / (focal + ∑ i, partner i)) ^ k =
        (∑ i, partner i) ^ k := by
    rw [← mul_pow]
    field_simp [hTotal]
  rw [mul_assoc, hratio]

theorem completeNormalization_eq_descFactorial (N k : ℕ) :
    completeNormalization N k =
      (N : ℝ) ^ k / ((N - 1).descFactorial k : ℝ) := by
  unfold completeNormalization
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  congr 1
  ring

/-- The complete-interaction normalization is at least one whenever the
interaction order fits in the vertex set. -/
theorem one_le_completeNormalization (N k : ℕ) (hkN : k + 1 ≤ N) :
    1 ≤ completeNormalization N k := by
  rw [completeNormalization_eq_descFactorial]
  have hdenNat : 0 < (N - 1).descFactorial k :=
    Nat.descFactorial_pos.mpr (by omega)
  have hden : 0 < ((N - 1).descFactorial k : ℝ) := by exact_mod_cast hdenNat
  apply (le_div_iff₀ hden).2
  simp only [one_mul]
  exact_mod_cast ((N - 1).descFactorial_le_pow k).trans
    (Nat.pow_le_pow_left (by omega) k)

/-- A denominator bound reducing the normalization estimate to an elementary
power ratio. -/
theorem completeNormalization_le_power_ratio (N k : ℕ) (hkN : k + 1 ≤ N) :
    completeNormalization N k ≤ (N : ℝ) ^ k / (N - k : ℕ) ^ k := by
  rw [completeNormalization_eq_descFactorial]
  have hNkNat : 0 < N - k := Nat.sub_pos_of_lt (by omega)
  have hNk : 0 < ((N - k : ℕ) : ℝ) := by exact_mod_cast hNkNat
  have hsmall : 0 < ((N - k : ℕ) : ℝ) ^ k := pow_pos hNk k
  have hden : ((N - k : ℕ) : ℝ) ^ k ≤
      ((N - 1).descFactorial k : ℝ) := by
    have hnat := Nat.pow_sub_le_descFactorial (N - 1) k
    have heq : N - 1 + 1 - k = N - k := by omega
    rw [heq] at hnat
    exact_mod_cast hnat
  exact div_le_div_of_nonneg_left (by positivity) hsmall hden

/-- Explicit `O_k(1/N)` control of the finite normalization.  The constant is
deliberately coarse; only dependence on the fixed order matters. -/
theorem completeNormalization_error_bound
    (N k : ℕ) (hk : 1 ≤ k) (hkN : k + 1 ≤ N) :
    0 ≤ completeNormalization N k - 1 ∧
      completeNormalization N k - 1 ≤
        (((2 * k ^ 2) ^ (k + 1) : ℕ) : ℝ) / N := by
  have hN : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlower := one_le_completeNormalization N k hkN
  constructor
  · linarith
  · by_cases hlarge : 2 * k ^ 2 ≤ N
    · have hkN' : k ≤ N := by omega
      have hsubcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by
        rw [Nat.cast_sub hkN']
      let r : ℝ := (k : ℝ) / N
      have hr0 : 0 ≤ r := div_nonneg (by positivity) hNreal.le
      have hksq : ((k : ℝ) ^ 2) / N ≤ 1 / 2 := by
        apply (div_le_iff₀ hNreal).2
        have hlarge' : 2 * (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hlarge
        nlinarith
      have hr1 : r ≤ 1 := by
        apply (div_le_iff₀ hNreal).2
        norm_num
        exact_mod_cast hkN'
      have hbase0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      let q : ℝ := (1 - r) ^ k
      have hq0 : 0 ≤ q := pow_nonneg hbase0 k
      have hbern : 1 - (k : ℝ) * r ≤ q := by
        have h := one_add_mul_le_pow (a := -r) (n := k) (by linarith)
        simpa [q, sub_eq_add_neg] using h
      have hkr : (k : ℝ) * r = ((k : ℝ) ^ 2) / N := by
        simp only [r]
        field_simp
      have hqhalf : 1 / 2 ≤ q := by
        rw [hkr] at hbern
        linarith
      have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hqhalf
      have hratioEq : (N : ℝ) ^ k / ((N - k : ℕ) : ℝ) ^ k = 1 / q := by
        rw [hsubcast]
        have hbaseEq : 1 - (k : ℝ) / N = ((N : ℝ) - k) / N := by
          field_simp
        simp only [q, r, hbaseEq, one_div]
        rw [div_pow]
        field_simp
      have hcq : completeNormalization N k ≤ 1 / q := by
        rw [← hratioEq]
        exact completeNormalization_le_power_ratio N k hkN
      have hqerr : 1 / q - 1 ≤ 2 * (((k : ℝ) ^ 2) / N) := by
        apply (sub_le_iff_le_add).2
        apply (div_le_iff₀ hqpos).2
        have ha0 : 0 ≤ ((k : ℝ) ^ 2) / N := by positivity
        have hqLower : 1 - ((k : ℝ) ^ 2) / N ≤ q := by
          simpa [hkr] using hbern
        nlinarith
      have hcoarse : 2 * (((k : ℝ) ^ 2) / N) ≤
          (((2 * k ^ 2) ^ (k + 1) : ℕ) : ℝ) / N := by
        rw [show 2 * (((k : ℝ) ^ 2) / N) = (2 * (k : ℝ) ^ 2) / N by ring]
        apply (div_le_div_iff_of_pos_right hNreal).2
        have hbase : 2 * k ^ 2 ≤ (2 * k ^ 2) ^ (k + 1) := by
          exact Nat.le_pow (by omega)
        exact_mod_cast hbase
      exact (sub_le_sub_right hcq 1).trans (hqerr.trans hcoarse)
    · have hsmallN : N ≤ 2 * k ^ 2 := by omega
      rw [completeNormalization_eq_descFactorial]
      have hdenNat : 0 < (N - 1).descFactorial k :=
        Nat.descFactorial_pos.mpr (by omega)
      have hdenOne : (1 : ℝ) ≤ ((N - 1).descFactorial k : ℝ) := by
        exact_mod_cast hdenNat
      have hpow0 : 0 ≤ (N : ℝ) ^ k := by positivity
      have hcPower : (N : ℝ) ^ k / ((N - 1).descFactorial k : ℝ) ≤
          (N : ℝ) ^ k := by
        exact (div_le_iff₀ (by exact_mod_cast hdenNat)).2
          (by nlinarith)
      have hpowBound : (N : ℝ) ^ k ≤
          (((2 * k ^ 2) ^ (k + 1) : ℕ) : ℝ) / N := by
        apply (le_div_iff₀ hNreal).2
        norm_cast
        calc
          N ^ k * N = N ^ (k + 1) := (pow_succ N k).symm
          _ ≤ (2 * k ^ 2) ^ (k + 1) := Nat.pow_le_pow_left hsmallN (k + 1)
      linarith

/-- An elementary error bound for a product of three factors near one. -/
theorem three_factor_error
    (c d p δ εd εp : ℝ)
    (hδ : 0 ≤ δ) (hεd : 0 ≤ εd)
    (hc : |c - 1| ≤ δ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : 1 - d ≤ εd)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 1 - p ≤ εp) :
    |c * d * p - 1| ≤ δ + εd + εp := by
  have hcpart : |c - 1| * d * p ≤ δ := by
    calc
      |c - 1| * d * p ≤ δ * d * p := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hd0) hp0
      _ ≤ δ * 1 * p := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd1 hδ) hp0
      _ ≤ δ * 1 * 1 := by
        exact mul_le_mul_of_nonneg_left hp1 (mul_nonneg hδ zero_le_one)
      _ = δ := by ring
  have hdabs : |d - 1| = 1 - d := by
    rw [abs_of_nonpos (sub_nonpos.mpr hd1)]
    ring
  have hdpart : |d - 1| * p ≤ εd := by
    rw [hdabs]
    calc
      (1 - d) * p ≤ εd * p := mul_le_mul_of_nonneg_right hd hp0
      _ ≤ εd * 1 := mul_le_mul_of_nonneg_left hp1 hεd
      _ = εd := mul_one _
  have hpabs : |p - 1| = 1 - p := by
    rw [abs_of_nonpos (sub_nonpos.mpr hp1)]
    ring
  rw [show c * d * p - 1 = (c - 1) * d * p + (d - 1) * p + (p - 1) by ring]
  calc
    |(c - 1) * d * p + (d - 1) * p + (p - 1)|
        ≤ |(c - 1) * d * p| + |(d - 1) * p| + |p - 1| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |c - 1| * d * p + |d - 1| * p + |p - 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg hp0]
    _ ≤ δ + εd + εp := by rw [hpabs]; linarith

/-- For `0 ≤ r ≤ 1`, deleting the focal mass changes the `k`-fold factor by
at most `k r`. -/
theorem one_sub_pow_error (r : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 1 - (1 - r) ^ k ∧
      1 - (1 - r) ^ k ≤ (k : ℝ) * r := by
  have hbase0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hbase1 : 1 - r ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - r) ^ k := pow_nonneg hbase0 k
  have hp1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ hbase0 hbase1
  have hbern : 1 + (k : ℝ) * (-r) ≤ (1 + (-r)) ^ k := by
    exact one_add_mul_le_pow (by linarith) k
  have hbern' : 1 - (k : ℝ) * r ≤ (1 - r) ^ k := by
    simpa [sub_eq_add_neg] using hbern
  constructor
  · linarith
  · linarith

/-- Exact error estimate for the complete-hypergraph ratio after normalized
partner weights have been introduced.  `c` is the finite-size normalization
factor `A_{N,m}/(m-1)!`. -/
theorem complete_ratio_error
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (M c δ r : ℝ) (k : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hM : 0 ≤ M) (hxM : ∀ i, x i ≤ M)
    (hsum : ∑ i, x i = 1)
    (hδ : 0 ≤ δ) (hc : |c - 1| ≤ δ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |c * Renewal.Collision.distinctMass x k * (1 - r) ^ k - 1| ≤
      δ + (Nat.choose k 2 : ℝ) * M + (k : ℝ) * r := by
  have hcollision := Renewal.Collision.elementary_symmetric_collision_bound
    x M hx hM hxM hsum k
  have hd0 := Renewal.Collision.distinctMass_nonnegative x hx k
  have hp := one_sub_pow_error r k hr0 hr1
  exact three_factor_error c (Renewal.Collision.distinctMass x k) ((1 - r) ^ k)
    δ ((Nat.choose k 2 : ℝ) * M) ((k : ℝ) * r)
    hδ (mul_nonneg (by positivity) hM)
    hc hd0 (sub_nonneg.mp hcollision.1) hcollision.2
    (pow_nonneg (sub_nonneg.mpr hr1) k)
    (pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith)) hp.2

/-- The manuscript's complete-layer estimate with an explicit constant that
depends only on the fixed interaction order `k = m-1`. -/
theorem complete_ratio_manuscript_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (N k : ℕ) (r rStar : ℝ)
    (hk : 1 ≤ k) (hkN : k + 1 ≤ N)
    (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrStar0 : 0 ≤ rStar) (hrStar : r ≤ rStar)
    (hxMax : ∀ i, x i ≤ rStar / (1 - r)) :
    |completeNormalization N k * Renewal.Collision.distinctMass x k *
          (1 - r) ^ k - 1| ≤
      completeErrorConstant k * (r + rStar + 1 / (N : ℝ)) := by
  let C0 := normalizationErrorConstant k
  let c := completeNormalization N k
  let d := Renewal.Collision.distinctMass x k
  let p := (1 - r) ^ k
  have hN : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hC0 : 0 ≤ C0 := by
    dsimp [C0, normalizationErrorConstant]
    positivity
  have hcOne : 1 ≤ c := one_le_completeNormalization N k hkN
  have hnorm := completeNormalization_error_bound N k hk hkN
  have hcErr : |c - 1| ≤ C0 / N := by
    rw [abs_of_nonneg hnorm.1]
    exact hnorm.2
  have hcollision := Renewal.Collision.elementary_symmetric_collision_bound
    x (rStar / (1 - r)) hx (div_nonneg hrStar0 (sub_nonneg.mpr hr1.le))
      hxMax hsum k
  have hd0 : 0 ≤ d := Renewal.Collision.distinctMass_nonnegative x hx k
  have hd1 : d ≤ 1 := sub_nonneg.mp hcollision.1
  have hp0 : 0 ≤ p := pow_nonneg (sub_nonneg.mpr hr1.le) k
  have hp1 : p ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hr1.le) (by linarith)
  by_cases hrHalf : r ≤ 1 / 2
  · have hden : 0 < 1 - r := sub_pos.mpr hr1
    have hM : rStar / (1 - r) ≤ 2 * rStar := by
      apply (div_le_iff₀ hden).2
      nlinarith
    have hfactor := complete_ratio_error x (rStar / (1 - r)) c (C0 / N) r k
      hx (div_nonneg hrStar0 hden.le) hxMax hsum
      (div_nonneg hC0 hNreal.le) hcErr hr0 hr1.le
    have hchoose0 : 0 ≤ (Nat.choose k 2 : ℝ) := by positivity
    have hbound :
        C0 / N + (Nat.choose k 2 : ℝ) * (rStar / (1 - r)) + (k : ℝ) * r ≤
          completeErrorConstant k * (r + rStar + 1 / (N : ℝ)) := by
      unfold completeErrorConstant
      dsimp only [C0]
      have hkreal : 0 ≤ (k : ℝ) := by positivity
      have hInv : 0 ≤ 1 / (N : ℝ) := by positivity
      calc
        C0 / N + (Nat.choose k 2 : ℝ) * (rStar / (1 - r)) + (k : ℝ) * r
            = C0 * (1 / N) + (Nat.choose k 2 : ℝ) * (rStar / (1 - r)) +
                (k : ℝ) * r := by ring
        _ ≤ C0 * (1 / N) + (Nat.choose k 2 : ℝ) * (2 * rStar) +
                (k : ℝ) * r := by
              gcongr
        _ ≤ (3 * C0 + 2 * (Nat.choose k 2 : ℝ) + k + 4) *
              (r + rStar + 1 / N) := by
              nlinarith
    exact hfactor.trans hbound
  · have hrHalf' : 1 / 2 < r := lt_of_not_ge hrHalf
    have hc0 : 0 ≤ c := hcOne.trans' zero_le_one
    have hdp : 0 ≤ d * p := mul_nonneg hd0 hp0
    have hdp1 : d * p ≤ 1 := (mul_le_mul hd1 hp1 hp0 zero_le_one).trans_eq (mul_one 1)
    have hratio0 : 0 ≤ c * d * p := by positivity
    have hratioLe : c * d * p ≤ c := by
      calc c * d * p = c * (d * p) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left hdp1 hc0
        _ = c := mul_one c
    have hcUpper : c ≤ 1 + C0 := by
      have hcDiff : c - 1 ≤ C0 / N := by
        exact (le_abs_self (c - 1)).trans hcErr
      have hdiv : C0 / (N : ℝ) ≤ C0 := by
        have hNone : 1 ≤ (N : ℝ) := by exact_mod_cast hN
        exact (div_le_self hC0 hNone)
      linarith
    have habs : |c * d * p - 1| ≤ 2 + C0 := by
      rw [abs_le]
      constructor <;> linarith
    have hconstant : 2 + C0 ≤ completeErrorConstant k *
        (r + rStar + 1 / (N : ℝ)) := by
      have hsum : 1 / 2 ≤ r + rStar + 1 / (N : ℝ) := by
        have : 0 ≤ 1 / (N : ℝ) := by positivity
        linarith
      unfold completeErrorConstant
      dsimp only [C0]
      have hchoose0 : 0 ≤ (Nat.choose k 2 : ℝ) := by positivity
      have hkreal : 0 ≤ (k : ℝ) := by positivity
      nlinarith
    exact habs.trans hconstant

/-- The probabilistic consequence in the manuscript: non-dominance forces the
complete-layer aggregate-to-target ratio to converge to one in probability.
The partner weights are allowed to depend on both system size and outcome. -/
theorem complete_ratio_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (hk : 1 ≤ k)
    (x : ∀ n, Ω → Fin (n + k) → ℝ)
    (r rStar : ℕ → Ω → ℝ)
    (hx : ∀ n ω i, 0 ≤ x n ω i)
    (hsum : ∀ n ω, ∑ i, x n ω i = 1)
    (hr0 : ∀ n ω, 0 ≤ r n ω)
    (hr1 : ∀ n ω, r n ω < 1)
    (hrStar0 : ∀ n ω, 0 ≤ rStar n ω)
    (hrStar : ∀ n ω, r n ω ≤ rStar n ω)
    (hxMax : ∀ n ω i, x n ω i ≤ rStar n ω / (1 - r n ω))
    (hNonDominance : TendstoInMeasure μ rStar atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun n ω => completeNormalization (n + k + 1) k *
        Renewal.Collision.distinctMass (x n ω) k * (1 - r n ω) ^ k)
      atTop (fun _ => 1) := by
  let C := completeErrorConstant k
  have hC : 0 < C := by
    dsimp [C, completeErrorConstant, normalizationErrorConstant]
    positivity
  have hrem : Tendsto (fun n : ℕ => C / (n + k + 1 : ℕ)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + (k + 1 : ℕ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop ((k + 1 : ℕ) : ℝ)
        tendsto_natCast_atTop_atTop
    have h := Filter.Tendsto.const_div_atTop hden C
    simpa [Nat.cast_add, Nat.add_assoc] using h
  have hdiff : TendstoInMeasure μ
      (fun n ω => completeNormalization (n + k + 1) k *
          Renewal.Collision.distinctMass (x n ω) k * (1 - r n ω) ^ k - 1)
      atTop (fun _ => 0) := by
    apply Renewal.SparsePreservation.tendstoInMeasure_zero_of_abs_le_add
      μ rStar _ (fun n => C / (n + k + 1 : ℕ)) (2 * C) (mul_pos two_pos hC)
      hrem
    · intro n ω
      have hfinite := complete_ratio_manuscript_bound (x n ω) (n + k + 1) k
        (r n ω) (rStar n ω) hk (by omega) (hx n ω) (hsum n ω)
        (hr0 n ω) (hr1 n ω) (hrStar0 n ω) (hrStar n ω) (hxMax n ω)
      calc
        |completeNormalization (n + k + 1) k *
              Renewal.Collision.distinctMass (x n ω) k * (1 - r n ω) ^ k - 1|
            ≤ C * (r n ω + rStar n ω + 1 / (n + k + 1 : ℕ)) := hfinite
        _ ≤ C * (2 * rStar n ω + 1 / (n + k + 1 : ℕ)) := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              linarith [hrStar n ω]
        _ = (2 * C) * |rStar n ω| + C / (n + k + 1 : ℕ) := by
              rw [abs_of_nonneg (hrStar0 n ω)]
              ring
    · exact hNonDominance
  rw [tendstoInMeasure_iff_norm] at hdiff ⊢
  simpa using hdiff

/-- Combined finite error estimate and probabilistic consequence of dynamic
complete-hypergraph preservation. -/
theorem dynamic_complete_hypergraph_preservation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (hk : 1 ≤ k)
    (x : ∀ n, Ω → Fin (n + k) → ℝ)
    (r rStar : ℕ → Ω → ℝ)
    (hx : ∀ n ω i, 0 ≤ x n ω i)
    (hsum : ∀ n ω, ∑ i, x n ω i = 1)
    (hr0 : ∀ n ω, 0 ≤ r n ω)
    (hr1 : ∀ n ω, r n ω < 1)
    (hrStar0 : ∀ n ω, 0 ≤ rStar n ω)
    (hrStar : ∀ n ω, r n ω ≤ rStar n ω)
    (hxMax : ∀ n ω i, x n ω i ≤ rStar n ω / (1 - r n ω))
    (hNonDominance : TendstoInMeasure μ rStar atTop (fun _ => 0)) :
    (∀ n ω,
      |completeNormalization (n + k + 1) k *
          Renewal.Collision.distinctMass (x n ω) k * (1 - r n ω) ^ k - 1| ≤
        completeErrorConstant k *
          (r n ω + rStar n ω + 1 / (n + k + 1 : ℕ))) ∧
      TendstoInMeasure μ
        (fun n ω => completeNormalization (n + k + 1) k *
          Renewal.Collision.distinctMass (x n ω) k * (1 - r n ω) ^ k)
        atTop (fun _ => 1) := by
  constructor
  · intro n ω
    exact complete_ratio_manuscript_bound (x n ω) (n + k + 1) k
      (r n ω) (rStar n ω) hk (by omega) (hx n ω) (hsum n ω)
      (hr0 n ω) (hr1 n ω) (hrStar0 n ω) (hrStar n ω) (hxMax n ω)
  · exact complete_ratio_tendstoInMeasure μ k hk x r rStar hx hsum hr0 hr1
      hrStar0 hrStar hxMax hNonDominance

/-- A finite convex mixture of complete-interaction layers inherits the
weighted sum of their error bounds. -/
theorem mixed_complete_ratio_error
    {Order : Type*} [Fintype Order]
    (q ratio error : Order → ℝ)
    (hq : ∀ m, 0 ≤ q m) (hqsum : ∑ m, q m = 1)
    (hlayer : ∀ m, |ratio m - 1| ≤ error m) :
    |(∑ m, q m * ratio m) - 1| ≤ ∑ m, q m * error m := by
  have hrearrange : (∑ m, q m * ratio m) - 1 =
      ∑ m, q m * (ratio m - 1) := by
    calc
      (∑ m, q m * ratio m) - 1 =
          (∑ m, q m * ratio m) - ∑ m, q m := by rw [hqsum]
      _ = ∑ m, (q m * ratio m - q m) := by rw [Finset.sum_sub_distrib]
      _ = ∑ m, q m * (ratio m - 1) := by
        apply Finset.sum_congr rfl
        intro m _
        ring
  rw [hrearrange]
  calc
    |∑ m, q m * (ratio m - 1)| ≤ ∑ m, |q m * (ratio m - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m, q m * |ratio m - 1| := by
      apply Finset.sum_congr rfl
      intro m _
      rw [abs_mul, abs_of_nonneg (hq m)]
    _ ≤ ∑ m, q m * error m := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (hlayer m) (hq m)

/-- A fixed finite mixture of complete layers converges in probability once
all layer errors are controlled by the same non-dominance variable. -/
theorem mixed_complete_tendstoInMeasure
    {Ω Order : Type*} [MeasurableSpace Ω] [Fintype Order]
    (μ : Measure Ω) (q C : Order → ℝ)
    (ratio : Order → ℕ → Ω → ℝ) (rStar : ℕ → Ω → ℝ)
    (hq : ∀ m, 0 ≤ q m) (hqsum : ∑ m, q m = 1)
    (hC : ∀ m, 0 ≤ C m)
    (hlayer : ∀ m n ω,
      |ratio m n ω - 1| ≤ C m * (2 * |rStar n ω| + 1 / (n + 1 : ℕ)))
    (hNonDominance : TendstoInMeasure μ rStar atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ m, q m * ratio m n ω)
      atTop (fun _ => 1) := by
  let Cbar : ℝ := 1 + ∑ m, q m * C m
  have hsum0 : 0 ≤ ∑ m, q m * C m := by
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (hq m) (hC m)
  have hCbar : 0 < Cbar := by
    dsimp only [Cbar]
    linarith
  have hrem : Tendsto (fun n : ℕ => Cbar / (n + 1 : ℕ)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => Cbar) atTop (𝓝 Cbar) := tendsto_const_nhds
    have hone : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := hconst.mul hone
    simpa [div_eq_mul_inv] using h
  have hdiff : TendstoInMeasure μ
      (fun n ω => (∑ m, q m * ratio m n ω) - 1) atTop (fun _ => 0) := by
    apply Renewal.SparsePreservation.tendstoInMeasure_zero_of_abs_le_add
      μ rStar _ (fun n => Cbar / (n + 1 : ℕ)) (2 * Cbar)
      (mul_pos two_pos hCbar) hrem
    · intro n ω
      have hmixed := mixed_complete_ratio_error q (fun m => ratio m n ω)
        (fun m => C m * (2 * |rStar n ω| + 1 / (n + 1 : ℕ)))
        hq hqsum (fun m => hlayer m n ω)
      have hcommon : 0 ≤ 2 * |rStar n ω| + 1 / (n + 1 : ℕ) := by positivity
      calc
        |(∑ m, q m * ratio m n ω) - 1|
            ≤ ∑ m, q m *
                (C m * (2 * |rStar n ω| + 1 / (n + 1 : ℕ))) := hmixed
        _ = (∑ m, q m * C m) *
              (2 * |rStar n ω| + 1 / (n + 1 : ℕ)) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro m _
              ring
        _ ≤ Cbar * (2 * |rStar n ω| + 1 / (n + 1 : ℕ)) := by
              apply mul_le_mul_of_nonneg_right _ hcommon
              dsimp only [Cbar]
              linarith
        _ = (2 * Cbar) * |rStar n ω| + Cbar / (n + 1 : ℕ) := by ring
    · exact hNonDominance
  rw [tendstoInMeasure_iff_norm] at hdiff ⊢
  simpa using hdiff

end Renewal.CompletePreservation
