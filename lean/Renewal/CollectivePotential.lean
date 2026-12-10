import Renewal.BirthDeathPotential
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
# Concrete two-age collective birth--death model

This module instantiates the generic birth--death potential with the rates in
the regularized-Weibull two-age reduction and separates the reversible weight
into its combinatorial, refresh, and smooth interaction factors.
-/

open scoped BigOperators
open Filter Topology

namespace Renewal.CollectivePotential

/-- Stirling remainder after removing the order-`n` entropy term from
`log(n!)`. Lean's convention `log 0 = 0` makes this definition harmless at
zero. -/
noncomputable def factorialRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log n - n)

/-- Entropy numerator associated with the binomial coefficient. -/
noncomputable def binomialEntropyCore (d k : ℕ) : ℝ :=
  (d : ℝ) * Real.log d - (k : ℝ) * Real.log k -
    ((d - k : ℕ) : ℝ) * Real.log (d - k)

/-- Exact factorial expansion of a binomial logarithm. -/
theorem log_choose_eq_log_factorials (d k : ℕ) (hk : k ≤ d) :
    Real.log (d.choose k : ℝ) =
      Real.log (d.factorial : ℝ) - Real.log (k.factorial : ℝ) -
        Real.log ((d - k).factorial : ℝ) := by
  have hdFact : (d.factorial : ℝ) ≠ 0 := by positivity
  have hkFact : (k.factorial : ℝ) ≠ 0 := by positivity
  have hdkFact : ((d - k).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_choose ℝ hk]
  rw [Real.log_div hdFact (mul_ne_zero hkFact hdkFact),
    Real.log_mul hkFact hdkFact]
  ring

/-- Exact entropy-plus-remainders decomposition, valid uniformly including
the endpoints `k = 0` and `k = d`. -/
theorem log_choose_sub_entropyCore (d k : ℕ) (hk : k ≤ d) :
    Real.log (d.choose k : ℝ) - binomialEntropyCore d k =
      factorialRemainder d - factorialRemainder k -
        factorialRemainder (d - k) := by
  rw [log_choose_eq_log_factorials d k hk]
  unfold binomialEntropyCore factorialRemainder
  push_cast [hk]
  ring

/-- Exact expression of the factorial remainder through Mathlib's Stirling
sequence. -/
theorem factorialRemainder_eq_stirling (n : ℕ) (hn : n ≠ 0) :
    factorialRemainder n =
      Real.log (Stirling.stirlingSeq n) + Real.log (2 * n : ℝ) / 2 := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [factorialRemainder, Stirling.log_stirlingSeq_formula]
  rw [Real.log_div hnReal (Real.exp_ne_zero 1), Real.log_exp]
  ring

/-- Uniform global bounds on the logarithmic Stirling sequence. -/
theorem log_stirlingSeq_bounds (n : ℕ) (hn : n ≠ 0) :
    1 - 12⁻¹ - Real.log 2 / 2 ≤ Real.log (Stirling.stirlingSeq n) ∧
      Real.log (Stirling.stirlingSeq n) ≤ 1 - Real.log 2 / 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  constructor
  · exact Stirling.log_stirlingSeq_bounded_by_constant q
  · have hanti := Stirling.log_stirlingSeq'_antitone (Nat.zero_le q)
    change Real.log (Stirling.stirlingSeq (q + 1)) ≤
      Real.log (Stirling.stirlingSeq (0 + 1)) at hanti
    simpa [Stirling.stirlingSeq_one, Real.log_div, Real.log_exp,
      Real.log_sqrt] using hanti

noncomputable def stirlingRemainderLower (n : ℕ) : ℝ :=
  1 - 12⁻¹ - Real.log 2 / 2 + Real.log (2 * n : ℝ) / 2

noncomputable def stirlingRemainderUpper (n : ℕ) : ℝ :=
  1 - Real.log 2 / 2 + Real.log (2 * n : ℝ) / 2

/-- A convenient positive envelope for all factorial remainders up to `d`. -/
noncomputable def stirlingEnvelope (d : ℕ) : ℝ :=
  |1 - 12⁻¹ - Real.log 2 / 2| + |1 - Real.log 2 / 2| +
    Real.log (2 * d : ℝ) / 2

/-- Global two-sided factorial remainder estimate inherited from Mathlib's
Stirling sequence bounds. -/
theorem factorialRemainder_bounds (n : ℕ) (hn : n ≠ 0) :
    stirlingRemainderLower n ≤ factorialRemainder n ∧
      factorialRemainder n ≤ stirlingRemainderUpper n := by
  rw [factorialRemainder_eq_stirling n hn]
  rcases log_stirlingSeq_bounds n hn with ⟨hl, hu⟩
  unfold stirlingRemainderLower stirlingRemainderUpper
  constructor <;> linarith

/-- Every nonzero factorial remainder below level `d` is controlled by one
logarithmic envelope depending only on `d`. -/
theorem abs_factorialRemainder_le_envelope
    (n d : ℕ) (hn : n ≠ 0) (hnd : n ≤ d) :
    |factorialRemainder n| ≤ stirlingEnvelope d := by
  rw [factorialRemainder_eq_stirling n hn]
  rcases log_stirlingSeq_bounds n hn with ⟨hl, hu⟩
  have hnpos : 0 < (2 * n : ℝ) := by positivity
  have hdpos : 0 < (2 * d : ℝ) := by
    have : 0 < d := lt_of_lt_of_le (Nat.zero_lt_of_ne_zero hn) hnd
    positivity
  have hlogle : Real.log (2 * n : ℝ) ≤ Real.log (2 * d : ℝ) := by
    apply Real.log_le_log hnpos
    exact_mod_cast Nat.mul_le_mul_left 2 hnd
  have hlognonneg : 0 ≤ Real.log (2 * n : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hseq : |Real.log (Stirling.stirlingSeq n)| ≤
      |1 - 12⁻¹ - Real.log 2 / 2| + |1 - Real.log 2 / 2| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (1 - 12⁻¹ - Real.log 2 / 2)
      have := abs_nonneg (1 - Real.log 2 / 2)
      linarith
    · have := le_abs_self (1 - Real.log 2 / 2)
      have := abs_nonneg (1 - 12⁻¹ - Real.log 2 / 2)
      linarith
  calc
    |Real.log (Stirling.stirlingSeq n) + Real.log (2 * n : ℝ) / 2| ≤
        |Real.log (Stirling.stirlingSeq n)| +
          |Real.log (2 * n : ℝ) / 2| := abs_add_le _ _
    _ = |Real.log (Stirling.stirlingSeq n)| +
          Real.log (2 * n : ℝ) / 2 := by
      rw [abs_of_nonneg (div_nonneg hlognonneg (by norm_num))]
    _ ≤ stirlingEnvelope d := by
      unfold stirlingEnvelope
      linarith

/-- A uniform logarithmic bound for the binomial entropy approximation,
valid on the full lattice including both endpoints. -/
theorem uniform_log_choose_entropy_error
    (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    |Real.log (d.choose k : ℝ) - binomialEntropyCore d k| ≤
      3 * stirlingEnvelope d := by
  rw [log_choose_sub_entropyCore d k hk]
  have hdRem := abs_factorialRemainder_le_envelope d d hd.ne' le_rfl
  have hkRem : |factorialRemainder k| ≤ stirlingEnvelope d := by
    by_cases hk0 : k = 0
    · simp [hk0, factorialRemainder, stirlingEnvelope]
      have hdTwo : (1 : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
      exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (div_nonneg (Real.log_nonneg hdTwo) (by norm_num))
    · exact abs_factorialRemainder_le_envelope k d hk0 hk
  have hdkRem : |factorialRemainder (d - k)| ≤ stirlingEnvelope d := by
    by_cases hdk0 : d - k = 0
    · simp [hdk0, factorialRemainder, stirlingEnvelope]
      have hdTwo : (1 : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
      exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (div_nonneg (Real.log_nonneg hdTwo) (by norm_num))
    · exact abs_factorialRemainder_le_envelope (d - k) d hdk0 (Nat.sub_le d k)
  calc
    |factorialRemainder d - factorialRemainder k - factorialRemainder (d - k)| ≤
        |factorialRemainder d| + |factorialRemainder k| +
          |factorialRemainder (d - k)| := by
      exact (abs_sub _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 3 * stirlingEnvelope d := by linarith

/-- The uniform Stirling envelope is sublinear.  This is the limiting input
needed to turn `uniform_log_choose_entropy_error` into a uniform `o(d)`
estimate. -/
theorem tendsto_stirlingEnvelope_div :
    Tendsto (fun n : ℕ => stirlingEnvelope (n + 1) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ :=
    |1 - 12⁻¹ - Real.log 2 / 2| + |1 - Real.log 2 / 2|
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htwo : Tendsto (fun n : ℕ => (2 * (n + 1) : ℝ)) atTop atTop := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      hcast.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  have hconst : Tendsto (fun n : ℕ => C / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hlog : Tendsto
      (fun n : ℕ => Real.log (2 * (n + 1) : ℝ) / (2 * (n + 1) : ℝ))
      atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto htwo).tendsto_div_nhds_zero
  convert hconst.add hlog using 1
  · funext n
    unfold stirlingEnvelope
    dsimp only [C]
    push_cast
    field_simp
  · ring

/-- Explicit two-sided entropy error for every interior binomial lattice
point.  The endpoint cases are exact because `choose d 0 = choose d d = 1`.
-/
theorem log_choose_entropy_error_bounds
    (d k : ℕ) (hk0 : 0 < k) (hkd : k < d) :
    stirlingRemainderLower d - stirlingRemainderUpper k -
        stirlingRemainderUpper (d - k) ≤
      Real.log (d.choose k : ℝ) - binomialEntropyCore d k ∧
    Real.log (d.choose k : ℝ) - binomialEntropyCore d k ≤
      stirlingRemainderUpper d - stirlingRemainderLower k -
        stirlingRemainderLower (d - k) := by
  have hd0 : d ≠ 0 := by omega
  have hk0' : k ≠ 0 := hk0.ne'
  have hdk0 : d - k ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hkd
  have hdBounds := factorialRemainder_bounds d hd0
  have hkBounds := factorialRemainder_bounds k hk0'
  have hdkBounds := factorialRemainder_bounds (d - k) hdk0
  rw [log_choose_sub_entropyCore d k hkd.le]
  constructor <;> linarith

/-- Birth rate of the two-age collective chain. -/
noncomputable def collectiveBirth
    (d : ℕ) (mu r a : ℝ) (m k : ℕ) : ℝ :=
  ((d - k : ℕ) : ℝ) * mu * r *
    (1 + a * (k : ℝ) / (d : ℝ)) ^ (m - 1)

/-- Death rate of the two-age collective chain. -/
noncomputable def collectiveDeath (mu : ℝ) (k : ℕ) : ℝ :=
  mu * (k : ℝ)

/-- The subtraction-free rate agrees with the density-dependent expression
displayed in the manuscript. -/
theorem collectiveBirth_eq_manuscript
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m k : ℕ) (hk : k ≤ d) :
    collectiveBirth d mu r a m k =
      (d : ℝ) * (1 - (k : ℝ) / (d : ℝ)) * mu * r *
        (1 + a * (k : ℝ) / (d : ℝ)) ^ (m - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold collectiveBirth
  rw [Nat.cast_sub hk]
  field_simp [hd0]

/-- Exact adjacent rate ratio; the common aging scale `mu` cancels. -/
theorem collective_rate_ratio
    (d : ℕ) (mu r a : ℝ) (m k : ℕ) (hmu : mu ≠ 0) :
    collectiveBirth d mu r a m k / collectiveDeath mu (k + 1) =
      (((d - k : ℕ) : ℝ) / (k + 1 : ℝ)) * r *
        (1 + a * (k : ℝ) / (d : ℝ)) ^ (m - 1) := by
  unfold collectiveBirth collectiveDeath
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hmu, hk1]
  norm_num [Nat.cast_add, Nat.cast_one]

/-- Falling-factorial part of the reversible weight. -/
noncomputable def combinatorialWeight (d k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ) / (j + 1 : ℝ)

/-- Smooth interaction part of the reversible weight. -/
noncomputable def interactionWeight (d : ℕ) (a : ℝ) (m k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k,
    (1 + a * (j : ℝ) / (d : ℝ)) ^ (m - 1)

/-- The falling-factorial part is exactly the binomial coefficient. -/
theorem combinatorialWeight_eq_choose (d k : ℕ) (hk : k ≤ d) :
    combinatorialWeight d k = (d.choose k : ℝ) := by
  induction k with
  | zero => simp [combinatorialWeight]
  | succ k ih =>
      have hk' : k ≤ d := Nat.le_trans (Nat.le_succ k) hk
      rw [combinatorialWeight, Finset.prod_range_succ]
      change (∏ j ∈ Finset.range k,
          ((d - j : ℕ) : ℝ) / (j + 1 : ℝ)) *
          (((d - k : ℕ) : ℝ) / (k + 1 : ℝ)) =
        (d.choose (k + 1) : ℝ)
      rw [← combinatorialWeight, ih hk']
      have hchoose := Nat.choose_succ_right_eq d k
      have hchooseReal :
          (d.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
            (d.choose k : ℝ) * ((d - k : ℕ) : ℝ) := by
        exact_mod_cast hchoose
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hk1]
      nlinarith

/-- Exact factorization of the unnormalized reversible weight.  This is the
finite identity from which the entropy/Stirling and smooth Riemann-sum pieces
of the stationary LDP are treated separately. -/
theorem collective_weight_factorization
    (d : ℕ) (mu r a : ℝ) (m k : ℕ) (hmu : mu ≠ 0) :
    BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k =
      combinatorialWeight d k * r ^ k * interactionWeight d a m k := by
  unfold BirthDeathPotential.weight combinatorialWeight interactionWeight
  simp_rw [collective_rate_ratio d mu r a m _ hmu]
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

/-- Closed reversible-weight formula with the exact binomial factor. -/
theorem collective_weight_eq_choose
    (d : ℕ) (mu r a : ℝ) (m k : ℕ) (hmu : mu ≠ 0) (hk : k ≤ d) :
    BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k =
      (d.choose k : ℝ) * r ^ k * interactionWeight d a m k := by
  rw [collective_weight_factorization d mu r a m k hmu,
    combinatorialWeight_eq_choose d k hk]

/-- Positivity of every concrete reversible weight on the finite state
space. -/
theorem collective_weight_pos
    (d : ℕ) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) (hk : k ≤ d) :
    0 < BirthDeathPotential.weight
      (collectiveBirth d mu r a m) (collectiveDeath mu) k := by
  rw [collective_weight_eq_choose d mu r a m k hmu hk]
  have hchoose : 0 < (d.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hinter : 0 < interactionWeight d a m k := by
    unfold interactionWeight
    apply Finset.prod_pos
    intro j _
    apply pow_pos
    have : 0 ≤ a * (j : ℝ) / (d : ℝ) := by positivity
    linarith
  positivity

/-- The interaction logarithm is the smooth finite Riemann sum appearing in
the continuum quasipotential. -/
theorem log_interactionWeight
    (d : ℕ) (a : ℝ) (m k : ℕ) (ha : 0 ≤ a) :
    Real.log (interactionWeight d a m k) =
      (m - 1 : ℕ) *
        ∑ j ∈ Finset.range k,
          Real.log (1 + a * (j : ℝ) / (d : ℝ)) := by
  unfold interactionWeight
  rw [Real.log_prod]
  · simp_rw [Real.log_pow]
    rw [Finset.mul_sum]
  · intro j hj
    apply (pow_pos _ _).ne'
    have hjnonneg : 0 ≤ a * (j : ℝ) / (d : ℝ) := by positivity
    linarith

/-- Uniform left-Riemann-sum error for the smooth interaction logarithm.
The error is explicit and independent of the lattice endpoint `k ≤ d`. -/
theorem interaction_riemann_sum_error
    (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) (a : ℝ) (ha : 0 ≤ a) :
    let f : ℝ → ℝ := fun x => Real.log (1 + a * x / (d : ℝ))
    let S : ℝ := ∑ j ∈ Finset.range k, f j
    let I : ℝ := ∫ x in (0 : ℝ)..k, f x
    0 ≤ I / (d : ℝ) - S / (d : ℝ) ∧
      I / (d : ℝ) - S / (d : ℝ) ≤ Real.log (1 + a) / (d : ℝ) := by
  dsimp only
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  let f : ℝ → ℝ := fun x => Real.log (1 + a * x / (d : ℝ))
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) k) := by
    intro x hx y hy hxy
    apply Real.log_le_log
    · have : 0 ≤ a * x / (d : ℝ) :=
        div_nonneg (mul_nonneg ha hx.1) hdReal.le
      linarith
    · have hcoef : 0 ≤ a / (d : ℝ) := div_nonneg ha hdReal.le
      calc
        1 + a * x / (d : ℝ) = 1 + (a / (d : ℝ)) * x := by ring
        _ ≤ 1 + (a / (d : ℝ)) * y :=
          by simpa [add_comm] using
            add_le_add_left (mul_le_mul_of_nonneg_left hxy hcoef) 1
        _ = 1 + a * y / (d : ℝ) := by ring
  have hleft : (∑ j ∈ Finset.range k, f j) ≤
      ∫ x in (0 : ℝ)..k, f x := by
    have hmono' : MonotoneOn f (Set.Icc (0 : ℝ) ((0 : ℝ) + k)) := by
      simpa using hmono
    simpa using hmono'.sum_le_integral
  have hright : (∫ x in (0 : ℝ)..k, f x) ≤
      ∑ j ∈ Finset.range k, f (j + 1) := by
    have hmono' : MonotoneOn f (Set.Icc (0 : ℝ) ((0 : ℝ) + k)) := by
      simpa using hmono
    simpa using hmono'.integral_le_sum
  have htel :
      (∑ j ∈ Finset.range k, f (j + 1)) -
          ∑ j ∈ Finset.range k, f j = f k - f 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (Finset.sum_range_sub (fun j : ℕ => f j) k)
  have hkRatio : (k : ℝ) / (d : ℝ) ≤ 1 := by
    exact (div_le_one hdReal).2 (by exact_mod_cast hk)
  have hfk : f k ≤ Real.log (1 + a) := by
    apply Real.log_le_log
    · have : 0 ≤ a * (k : ℝ) / (d : ℝ) :=
        div_nonneg (mul_nonneg ha (Nat.cast_nonneg k)) hdReal.le
      linarith
    ·
      have hmul : a * ((k : ℝ) / (d : ℝ)) ≤ a :=
        mul_le_of_le_one_right ha hkRatio
      calc
        1 + a * (k : ℝ) / (d : ℝ) =
            1 + a * ((k : ℝ) / (d : ℝ)) := by ring
        _ ≤ 1 + a := by simpa [add_comm] using add_le_add_left hmul 1
  have hf0 : f 0 = 0 := by simp [f]
  constructor
  · rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr hleft) hdReal.le
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hdReal).2
    calc
      (∫ x in (0 : ℝ)..k, f x) - ∑ j ∈ Finset.range k, f j ≤
          (∑ j ∈ Finset.range k, f (j + 1)) -
            ∑ j ∈ Finset.range k, f j := sub_le_sub_right hright _
      _ = f k - f 0 := htel
      _ ≤ Real.log (1 + a) := by rw [hf0, sub_zero]; exact hfk

/-- Rescaling the lattice-coordinate interaction integral produces the
dimensionless continuum integral on `[0,k/d]`. -/
theorem interaction_integral_rescale
    (d k : ℕ) (hd : 0 < d) (a : ℝ) :
    (∫ x in (0 : ℝ)..k,
        Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) =
      ∫ y in (0 : ℝ)..(k : ℝ) / (d : ℝ), Real.log (1 + a * y) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := intervalIntegral.inv_mul_integral_comp_div
    (f := fun y : ℝ => Real.log (1 + a * y))
    (a := (0 : ℝ)) (b := (k : ℝ)) (d : ℝ)
  rw [zero_div] at h
  convert h using 1
  · field_simp [hd0]

/-- The manuscript's continuum quasipotential, written in an integral form
that is valid without a special case at `a = 0`. -/
noncomputable def collectiveQuasipotential
    (r a : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  x * Real.log x + (1 - x) * Real.log (1 - x) - x * Real.log r -
    (m - 1 : ℕ) * (∫ y in (0 : ℝ)..x, Real.log (1 + a * y))

/-- Closed antiderivative for the smooth interaction contribution. -/
theorem interaction_integral_closed (a x : ℝ) (ha : a ≠ 0) :
    (∫ y in (0 : ℝ)..x, Real.log (1 + a * y)) =
      ((1 + a * x) * Real.log (1 + a * x) - (1 + a * x) + 1) / a := by
  have h := intervalIntegral.mul_integral_comp_mul_add
    (f := Real.log) (a := (0 : ℝ)) (b := x) a 1
  rw [integral_log] at h
  have hform :
      a * (∫ y in (0 : ℝ)..x, Real.log (1 + a * y)) =
        (1 + a * x) * Real.log (1 + a * x) - (1 + a * x) + 1 := by
    simpa only [zero_mul, zero_add, Real.log_one, mul_zero, sub_zero,
      add_comm] using h
  apply (eq_div_iff ha).2
  exact (mul_comm _ _).trans hform

/-- The explicit quasipotential formula displayed in the manuscript. -/
theorem collectiveQuasipotential_closed
    (r a : ℝ) (m : ℕ) (x : ℝ) (ha : a ≠ 0) :
    collectiveQuasipotential r a m x =
      x * Real.log x + (1 - x) * Real.log (1 - x) - x * Real.log r -
        ((m - 1 : ℕ) : ℝ) / a *
          ((1 + a * x) * Real.log (1 + a * x) - (1 + a * x) + 1) := by
  rw [collectiveQuasipotential, interaction_integral_closed a x ha]
  ring

/-- Continuity of the manuscript quasipotential, including its logarithmic
endpoints.  The key input is Mathlib's global continuity theorem for
`x * log x`. -/
theorem continuous_collectiveQuasipotential
    (r a : ℝ) (m : ℕ) (ha : a ≠ 0) :
    Continuous (collectiveQuasipotential r a m) := by
  have hself : Continuous (fun x : ℝ => x * Real.log x) :=
    Real.continuous_mul_log
  have honeMinus : Continuous
      (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    hself.comp (continuous_const.sub continuous_id)
  have haffine : Continuous
      (fun x : ℝ => (1 + a * x) * Real.log (1 + a * x)) :=
    hself.comp (continuous_const.add (continuous_const.mul continuous_id))
  rw [show collectiveQuasipotential r a m = fun x : ℝ =>
      x * Real.log x + (1 - x) * Real.log (1 - x) - x * Real.log r -
        ((m - 1 : ℕ) : ℝ) / a *
          ((1 + a * x) * Real.log (1 + a * x) - (1 + a * x) + 1) by
    funext x
    exact collectiveQuasipotential_closed r a m x ha]
  exact ((hself.add honeMinus).sub (continuous_id.mul continuous_const)).sub
    (continuous_const.mul
      ((haffine.sub (continuous_const.add
        (continuous_const.mul continuous_id))).add continuous_const))

/-- Exact conversion of the factorial entropy core to binary entropy at the
lattice density `k/d`.  Lean's convention `log 0 = 0` covers both endpoints.
-/
theorem neg_entropyCore_div_eq_binaryEntropy
    (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    -binomialEntropyCore d k / (d : ℝ) =
      (k : ℝ) / (d : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) +
        (1 - (k : ℝ) / (d : ℝ)) *
          Real.log (1 - (k : ℝ) / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [binomialEntropyCore]
  rcases eq_or_ne k d with rfl | hkd
  · simp [binomialEntropyCore, hd0]
  have hklt : k < d := lt_of_le_of_ne hk hkd
  have hkReal0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hdkReal0 : ((d - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_iff_lt.mpr hklt)
  have hratio : 1 - (k : ℝ) / (d : ℝ) =
      ((d - k : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hd0]
  rw [hratio, Real.log_div hkReal0 hd0, Real.log_div hdkReal0 hd0]
  unfold binomialEntropyCore
  field_simp [hd0]
  push_cast [hk]
  ring

/-- The finite-`d` continuum potential obtained by replacing the smooth
interaction sum by its integral while retaining the exact entropy core. -/
noncomputable def scaledCollectivePotential
    (d : ℕ) (r a : ℝ) (m k : ℕ) : ℝ :=
  -binomialEntropyCore d k / (d : ℝ) -
    (k : ℝ) / (d : ℝ) * Real.log r -
    (m - 1 : ℕ) *
      (∫ x in (0 : ℝ)..k,
        Real.log (1 + a * x / (d : ℝ))) / (d : ℝ)

/-- The finite scaled potential is exactly the manuscript quasipotential at
the lattice density. -/
theorem scaledCollectivePotential_eq_quasipotential
    (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) (r a : ℝ) (m : ℕ) :
    scaledCollectivePotential d r a m k =
      collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ)) := by
  rw [scaledCollectivePotential, collectiveQuasipotential,
    neg_entropyCore_div_eq_binaryEntropy d k hd hk,
    ← interaction_integral_rescale d k hd a]
  ring

/-- A single error envelope for both the binomial/Stirling and smooth
interaction approximations. -/
noncomputable def collectiveApproximationEnvelope
    (d : ℕ) (a : ℝ) (m : ℕ) : ℝ :=
  3 * stirlingEnvelope d / (d : ℝ) +
    (m - 1 : ℕ) * Real.log (1 + a) / (d : ℝ)

/-- For fixed model parameters, the collective approximation envelope
vanishes along positive system sizes. -/
theorem tendsto_collectiveApproximationEnvelope (a : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => collectiveApproximationEnvelope (n + 1) a m)
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hstirling : Tendsto
      (fun n : ℕ => 3 * (stirlingEnvelope (n + 1) / (n + 1 : ℝ)))
      atTop (𝓝 0) :=
    by simpa using tendsto_stirlingEnvelope_div.const_mul 3
  have hinteraction : Tendsto
      (fun n : ℕ => ((m - 1 : ℕ) : ℝ) * Real.log (1 + a) / (n + 1 : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  convert hstirling.add hinteraction using 1
  · funext n
    unfold collectiveApproximationEnvelope
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · ring

/-- Exact logarithmic decomposition of a positive collective weight. -/
theorem log_collective_weight
    (d : ℕ) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) (hk : k ≤ d) :
    Real.log (BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k) =
      Real.log (combinatorialWeight d k) +
        (k : ℝ) * Real.log r + Real.log (interactionWeight d a m k) := by
  have hcomb : 0 < combinatorialWeight d k := by
    unfold combinatorialWeight
    apply Finset.prod_pos
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjd : j < d := hjk.trans_le hk
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hjd) (by positivity)
  have hinter : 0 < interactionWeight d a m k := by
    unfold interactionWeight
    apply Finset.prod_pos
    intro j _
    apply pow_pos
    have hjnonneg : 0 ≤ a * (j : ℝ) / (d : ℝ) := by positivity
    linarith
  rw [collective_weight_factorization d mu r a m k hmu]
  rw [show combinatorialWeight d k * r ^ k * interactionWeight d a m k =
      combinatorialWeight d k * (r ^ k * interactionWeight d a m k) by ring]
  rw [
    Real.log_mul hcomb.ne' (mul_ne_zero (pow_ne_zero k hr.ne') hinter.ne'),
    Real.log_mul (pow_ne_zero k hr.ne') hinter.ne', Real.log_pow]
  ring

/-- Fully expanded logarithm of the concrete reversible weight. -/
theorem log_collective_weight_closed
    (d : ℕ) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) (hk : k ≤ d) :
    Real.log (BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k) =
      Real.log (d.choose k : ℝ) + (k : ℝ) * Real.log r +
        (m - 1 : ℕ) *
          ∑ j ∈ Finset.range k,
            Real.log (1 + a * (j : ℝ) / (d : ℝ)) := by
  rw [log_collective_weight d mu r a m k hmu hr ha hk,
    combinatorialWeight_eq_choose d k hk,
    log_interactionWeight d a m k ha]

/-- Exact assembly of the entropy and smooth-interaction approximation
errors.  No limiting argument or asymptotic notation is hidden here. -/
theorem normalized_log_weight_add_scaledPotential
    (d : ℕ) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) (hk : k ≤ d) :
    Real.log (BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k) / (d : ℝ) +
        scaledCollectivePotential d r a m k =
      (Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ) -
        (m - 1 : ℕ) *
          ((∫ x in (0 : ℝ)..k,
              Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
            (∑ j ∈ Finset.range k,
              Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ)) := by
  rw [log_collective_weight_closed d mu r a m k hmu hr ha hk]
  unfold scaledCollectivePotential
  ring

/-- Uniform approximation of every normalized log reversible weight by the
scaled continuum potential.  The bound holds at both lattice endpoints and
its right-hand side tends to zero with `d`. -/
theorem normalized_log_weight_uniform_bound
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) (hk : k ≤ d) :
    |Real.log (BirthDeathPotential.weight
          (collectiveBirth d mu r a m) (collectiveDeath mu) k) / (d : ℝ) +
        scaledCollectivePotential d r a m k| ≤
      collectiveApproximationEnvelope d a m := by
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbin := uniform_log_choose_entropy_error d k hd hk
  have hbinDiv :
      |(Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ)| ≤
        3 * stirlingEnvelope d / (d : ℝ) := by
    rw [abs_div, abs_of_pos hdReal]
    exact (div_le_div_iff_of_pos_right hdReal).2 hbin
  have hinter := interaction_riemann_sum_error d k hd hk a ha
  dsimp only at hinter
  have hm : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
  rw [normalized_log_weight_add_scaledPotential d mu r a m k hmu hr ha hk]
  unfold collectiveApproximationEnvelope
  calc
    |(Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ) -
        (m - 1 : ℕ) *
          ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
            (∑ j ∈ Finset.range k,
              Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ))| ≤
      |(Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ)| +
        |((m - 1 : ℕ) : ℝ) *
          ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
            (∑ j ∈ Finset.range k,
              Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ))| := by
      simpa [sub_eq_add_neg] using
        abs_add_le
          ((Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ))
          (-((m - 1 : ℕ) : ℝ) *
            ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
              (∑ j ∈ Finset.range k,
                Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ)))
    _ = |(Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ)| +
        ((m - 1 : ℕ) : ℝ) *
          ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
            (∑ j ∈ Finset.range k,
              Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg hm hinter.1)]
    _ ≤ 3 * stirlingEnvelope d / (d : ℝ) +
        ((m - 1 : ℕ) : ℝ) * (Real.log (1 + a) / (d : ℝ)) :=
      add_le_add hbinDiv (mul_le_mul_of_nonneg_left hinter.2 hm)
    _ = 3 * stirlingEnvelope d / (d : ℝ) +
        (m - 1 : ℕ) * Real.log (1 + a) / (d : ℝ) := by ring

/-- Uniform convergence of the normalized concrete reversible weights to the
scaled continuum potential, simultaneously over the full finite lattice. -/
theorem uniform_normalized_log_weight_convergence
    (mu r a : ℝ) (m : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n + 1,
      |Real.log (BirthDeathPotential.weight
            (collectiveBirth (n + 1) mu r a m)
            (collectiveDeath mu) k) / (n + 1 : ℝ) +
          scaledCollectivePotential (n + 1) r a m k| < ε := by
  intro ε hε
  have hevent : ∀ᶠ n : ℕ in atTop,
      collectiveApproximationEnvelope (n + 1) a m < ε :=
    (tendsto_collectiveApproximationEnvelope a m).eventually
      (Iio_mem_nhds hε)
  filter_upwards [hevent] with n hn
  intro k hk
  simpa [Nat.cast_add, Nat.cast_one] using
    (normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m k hmu hr ha hk).trans_lt hn

/-- The manuscript's uniform weight--quasipotential approximation, now stated
directly with the dimensionless continuum quasipotential `V_r`. -/
theorem uniform_normalized_log_weight_to_quasipotential
    (mu r a : ℝ) (m : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n + 1,
      |Real.log (BirthDeathPotential.weight
            (collectiveBirth (n + 1) mu r a m)
            (collectiveDeath mu) k) / (n + 1 : ℝ) +
          collectiveQuasipotential r a m
            ((k : ℝ) / (n + 1 : ℝ))| < ε := by
  intro ε hε
  filter_upwards [uniform_normalized_log_weight_convergence
    mu r a m hmu hr ha ε hε] with n hn
  intro k hk
  have h := hn k hk
  rw [scaledCollectivePotential_eq_quasipotential
    (n + 1) k (by omega) hk r a m] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Fully explicit uniform-in-the-lattice-point comparison between the
normalized reversible weight and the scaled continuum potential, for
interior points.  The two endpoint cases have zero binomial entropy error
and can be handled directly. -/
theorem normalized_log_weight_error_bounds
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m k : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a)
    (hk0 : 0 < k) (hkd : k < d) :
    (stirlingRemainderLower d - stirlingRemainderUpper k -
          stirlingRemainderUpper (d - k)) / (d : ℝ) -
        (m - 1 : ℕ) * Real.log (1 + a) / (d : ℝ) ≤
      Real.log (BirthDeathPotential.weight
          (collectiveBirth d mu r a m) (collectiveDeath mu) k) / (d : ℝ) +
        scaledCollectivePotential d r a m k ∧
    Real.log (BirthDeathPotential.weight
          (collectiveBirth d mu r a m) (collectiveDeath mu) k) / (d : ℝ) +
        scaledCollectivePotential d r a m k ≤
      (stirlingRemainderUpper d - stirlingRemainderLower k -
          stirlingRemainderLower (d - k)) / (d : ℝ) := by
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hentropy := log_choose_entropy_error_bounds d k hk0 hkd
  have hinter := interaction_riemann_sum_error d k hd hkd.le a ha
  dsimp only at hinter
  rw [normalized_log_weight_add_scaledPotential d mu r a m k
    hmu hr ha hkd.le]
  constructor
  · have hentropy' := (div_le_div_iff_of_pos_right hdReal).2 hentropy.1
    have hm : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have hinter' := mul_le_mul_of_nonneg_left hinter.2 hm
    calc
      (stirlingRemainderLower d - stirlingRemainderUpper k -
            stirlingRemainderUpper (d - k)) / (d : ℝ) -
          (m - 1 : ℕ) * Real.log (1 + a) / (d : ℝ) =
        (stirlingRemainderLower d - stirlingRemainderUpper k -
            stirlingRemainderUpper (d - k)) / (d : ℝ) -
          (m - 1 : ℕ) * (Real.log (1 + a) / (d : ℝ)) := by ring
      _ ≤ (Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ) -
          (m - 1 : ℕ) *
            ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
              (∑ j ∈ Finset.range k,
                Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ)) :=
        sub_le_sub hentropy' hinter'
  · have hentropy' := (div_le_div_iff_of_pos_right hdReal).2 hentropy.2
    have hm : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    calc
      (Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ) -
          (m - 1 : ℕ) *
            ((∫ x in (0 : ℝ)..k, Real.log (1 + a * x / (d : ℝ))) / (d : ℝ) -
              (∑ j ∈ Finset.range k,
                Real.log (1 + a * (j : ℝ) / (d : ℝ))) / (d : ℝ)) ≤
        (Real.log (d.choose k : ℝ) - binomialEntropyCore d k) / (d : ℝ) :=
          sub_le_self _ (mul_nonneg hm hinter.1)
      _ ≤ (stirlingRemainderUpper d - stirlingRemainderLower k -
          stirlingRemainderLower (d - k)) / (d : ℝ) := hentropy'

end Renewal.CollectivePotential
