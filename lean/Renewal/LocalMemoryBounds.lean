import Mathlib

/-!
# Quantitative local-memory bounds

Finite Hilbert-space estimates behind the graphical local-memory theorem and
the one-trigger defect estimate.
-/

open scoped BigOperators RealInnerProductSpace

namespace Renewal
namespace LocalMemoryBounds

/-- The graphical `L²` inputs imply the exact local-memory bound after
Cauchy--Schwarz and local-sector contraction. -/
theorem graphical_local_memory
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H G evolvedG : E) (Gamma LH LG kappa : ℝ) (d ell : ℕ)
    (hd : 0 < d) (_hell : 1 ≤ ell)
    (hLH : 0 ≤ LH) (_hLG : 0 ≤ LG) (hkappa : 0 ≤ kappa)
    (hGamma : Gamma = @inner ℝ E _ H evolvedG)
    (hH : ‖H‖ ≤ LH / Real.sqrt (2 * (d : ℝ)))
    (hG : ‖G‖ ≤ LG / Real.sqrt (2 * (d : ℝ)))
    (hevolved : ‖evolvedG‖ ≤ kappa ^ (ell - 1) * ‖G‖) :
    |Gamma| ≤ LH * LG / (2 * (d : ℝ)) * kappa ^ (ell - 1) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < Real.sqrt (2 * (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsqrt : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
  have hkpow : 0 ≤ kappa ^ (ell - 1) := pow_nonneg hkappa _
  have hevolved' : ‖evolvedG‖ ≤
      kappa ^ (ell - 1) * (LG / Real.sqrt (2 * (d : ℝ))) :=
    hevolved.trans (mul_le_mul_of_nonneg_left hG hkpow)
  have hLHdiv : 0 ≤ LH / Real.sqrt (2 * (d : ℝ)) :=
    div_nonneg hLH hden.le
  rw [hGamma]
  calc
    |@inner ℝ E _ H evolvedG| ≤ ‖H‖ * ‖evolvedG‖ := abs_real_inner_le_norm _ _
    _ ≤ (LH / Real.sqrt (2 * (d : ℝ))) *
          (kappa ^ (ell - 1) * (LG / Real.sqrt (2 * (d : ℝ)))) := by
      exact mul_le_mul hH hevolved' (norm_nonneg _) hLHdiv
    _ = LH * LG / (2 * (d : ℝ)) * kappa ^ (ell - 1) := by
      calc
        (LH / Real.sqrt (2 * (d : ℝ))) *
            (kappa ^ (ell - 1) * (LG / Real.sqrt (2 * (d : ℝ)))) =
          LH * LG * kappa ^ (ell - 1) /
            Real.sqrt (2 * (d : ℝ)) ^ 2 := by
              field_simp [hden.ne']
        _ = LH * LG / (2 * (d : ℝ)) * kappa ^ (ell - 1) := by
          rw [hsqrt]
          ring

/-- If a reducing collective sector contributes zero, the graphical local
estimate is the bound for the complete residual covariance. -/
theorem total_local_memory
    (total localPart collective bound : ℝ)
    (hsplit : total = collective + localPart) (hcollective : collective = 0)
    (hlocal : |localPart| ≤ bound) : |total| ≤ bound := by
  rw [hsplit, hcollective, zero_add]
  exact hlocal

/-- First-Hoeffding-sector expansion with explicit remainder control.  The
identity `hleading` is the conditional-independence/centering calculation;
the four norm bounds are exactly the `d⁻¹²` leading and `d⁻¹` remainder
orders from the manuscript. -/
theorem one_branch_memory_coefficient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (leadingH leadingG remainderH remainderG : E)
    (Gamma gamma A B CH CG d : ℝ)
    (hd : 1 ≤ d) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hCH : 0 ≤ CH) (_hCG : 0 ≤ CG)
    (hGamma : Gamma = @inner ℝ E _
      (leadingH + remainderH) (leadingG + remainderG))
    (hleading : @inner ℝ E _ leadingH leadingG = gamma / d)
    (hLeadingH : ‖leadingH‖ ≤ A / Real.sqrt d)
    (hLeadingG : ‖leadingG‖ ≤ B / Real.sqrt d)
    (hRemainderH : ‖remainderH‖ ≤ CH / d)
    (hRemainderG : ‖remainderG‖ ≤ CG / d) :
    |Gamma - gamma / d| ≤
      A * CG / (Real.sqrt d * d) +
      CH * B / (d * Real.sqrt d) + CH * CG / (d * d) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hsqrt0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hLH0 : 0 ≤ A / Real.sqrt d := div_nonneg hA hsqrt0.le
  have hRH0 : 0 ≤ CH / d := div_nonneg hCH hd0.le
  have hfirst : |@inner ℝ E _ leadingH remainderG| ≤
      A * CG / (Real.sqrt d * d) := by
    calc
      |@inner ℝ E _ leadingH remainderG| ≤
          ‖leadingH‖ * ‖remainderG‖ := abs_real_inner_le_norm _ _
      _ ≤ (A / Real.sqrt d) * (CG / d) :=
        mul_le_mul hLeadingH hRemainderG (norm_nonneg _) hLH0
      _ = A * CG / (Real.sqrt d * d) := by field_simp
  have hsecond : |@inner ℝ E _ remainderH leadingG| ≤
      CH * B / (d * Real.sqrt d) := by
    calc
      |@inner ℝ E _ remainderH leadingG| ≤
          ‖remainderH‖ * ‖leadingG‖ := abs_real_inner_le_norm _ _
      _ ≤ (CH / d) * (B / Real.sqrt d) :=
        mul_le_mul hRemainderH hLeadingG (norm_nonneg _) hRH0
      _ = CH * B / (d * Real.sqrt d) := by field_simp
  have hthird : |@inner ℝ E _ remainderH remainderG| ≤
      CH * CG / (d * d) := by
    calc
      |@inner ℝ E _ remainderH remainderG| ≤
          ‖remainderH‖ * ‖remainderG‖ := abs_real_inner_le_norm _ _
      _ ≤ (CH / d) * (CG / d) :=
        mul_le_mul hRemainderH hRemainderG (norm_nonneg _) hRH0
      _ = CH * CG / (d * d) := by field_simp
  have hexpand : Gamma - gamma / d =
      @inner ℝ E _ leadingH remainderG +
      @inner ℝ E _ remainderH leadingG +
      @inner ℝ E _ remainderH remainderG := by
    rw [hGamma, inner_add_left, inner_add_right, inner_add_right, hleading]
    ring
  rw [hexpand]
  calc
    |@inner ℝ E _ leadingH remainderG +
        @inner ℝ E _ remainderH leadingG +
        @inner ℝ E _ remainderH remainderG| ≤
      |@inner ℝ E _ leadingH remainderG| +
        |@inner ℝ E _ remainderH leadingG| +
        |@inner ℝ E _ remainderH remainderG| := by
          linarith [abs_add_le
            (@inner ℝ E _ leadingH remainderG)
            (@inner ℝ E _ remainderH leadingG),
            abs_add_le
              (@inner ℝ E _ leadingH remainderG +
                @inner ℝ E _ remainderH leadingG)
              (@inner ℝ E _ remainderH remainderG)]
    _ ≤ A * CG / (Real.sqrt d * d) +
        CH * B / (d * Real.sqrt d) + CH * CG / (d * d) :=
      add_le_add (add_le_add hfirst hsecond) hthird

/-- Cauchy--Schwarz plus contraction gives the displayed decay of the
one-branch coefficient. -/
theorem one_branch_coefficient_decay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (psi phi evolvedPhi : E) (gamma kappa : ℝ) (ell : ℕ)
    (_hkappa : 0 ≤ kappa)
    (hgamma : gamma = @inner ℝ E _ psi evolvedPhi)
    (hevolved : ‖evolvedPhi‖ ≤ kappa ^ (ell - 1) * ‖phi‖) :
    |gamma| ≤ ‖psi‖ * ‖phi‖ * kappa ^ (ell - 1) := by
  rw [hgamma]
  calc
    |@inner ℝ E _ psi evolvedPhi| ≤ ‖psi‖ * ‖evolvedPhi‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖psi‖ * (kappa ^ (ell - 1) * ‖phi‖) :=
      mul_le_mul_of_nonneg_left hevolved (norm_nonneg _)
    _ = ‖psi‖ * ‖phi‖ * kappa ^ (ell - 1) := by ring

/-- Complete exact-coefficient package. -/
theorem explicit_one_branch_local_memory_coefficient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (leadingH leadingG remainderH remainderG psi phi evolvedPhi : E)
    (Gamma gamma A B CH CG d kappa : ℝ) (ell : ℕ)
    (hd : 1 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCH : 0 ≤ CH) (hCG : 0 ≤ CG) (hkappa : 0 ≤ kappa)
    (hGamma : Gamma = @inner ℝ E _
      (leadingH + remainderH) (leadingG + remainderG))
    (hleading : @inner ℝ E _ leadingH leadingG = gamma / d)
    (hLeadingH : ‖leadingH‖ ≤ A / Real.sqrt d)
    (hLeadingG : ‖leadingG‖ ≤ B / Real.sqrt d)
    (hRemainderH : ‖remainderH‖ ≤ CH / d)
    (hRemainderG : ‖remainderG‖ ≤ CG / d)
    (hgamma : gamma = @inner ℝ E _ psi evolvedPhi)
    (hevolved : ‖evolvedPhi‖ ≤ kappa ^ (ell - 1) * ‖phi‖) :
    (|Gamma - gamma / d| ≤
      A * CG / (Real.sqrt d * d) +
      CH * B / (d * Real.sqrt d) + CH * CG / (d * d)) ∧
    |gamma| ≤ ‖psi‖ * ‖phi‖ * kappa ^ (ell - 1) := by
  exact ⟨one_branch_memory_coefficient leadingH leadingG remainderH remainderG
      Gamma gamma A B CH CG d hd hA hB hCH hCG hGamma hleading hLeadingH
      hLeadingG hRemainderH hRemainderG,
    one_branch_coefficient_decay psi phi evolvedPhi gamma kappa ell hkappa
      hgamma hevolved⟩

/-- A normalized empirical sum. -/
noncomputable def normalizedEmpirical {X : Type*} [Fintype X] (value : X → ℝ) : ℝ :=
  (∑ i, value i) / Fintype.card X

/-- Replacing one bounded coordinate changes a normalized empirical sum by
at most `2 M / d`.  This is the exact one-trigger estimate used to absorb a
single triggering branch into the `O(d⁻¹)` first-sector remainder. -/
theorem single_trigger_normalizedEmpirical_bound
    {X : Type*} [Fintype X] [DecidableEq X]
    (value : X → ℝ) (trigger : X) (replacement M : ℝ)
    (hcard : 0 < Fintype.card X)
    (hvalue : ∀ i, |value i| ≤ M) (hreplacement : |replacement| ≤ M) :
    |normalizedEmpirical (Function.update value trigger replacement) -
        normalizedEmpirical value| ≤
      2 * M / Fintype.card X := by
  have hcardR : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  rw [normalizedEmpirical, normalizedEmpirical,
    Finset.sum_update_of_mem (Finset.mem_univ trigger)]
  have hfinset : Finset.univ \ {trigger} = Finset.univ.erase trigger := by
    ext i
    simp
  rw [hfinset]
  have hsumOld : ∑ i, value i =
      value trigger + ∑ i ∈ Finset.univ.erase trigger, value i := by
    rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ trigger)]
    rw [hfinset]
  have hupdated : replacement + ∑ i ∈ Finset.univ.erase trigger, value i =
      (∑ i, value i) + replacement - value trigger := by
    rw [hsumOld]
    ring
  rw [hupdated]
  have hdiff :
      ((∑ i, value i) + replacement - value trigger) /
          (Fintype.card X : ℝ) - (∑ i, value i) /
            (Fintype.card X : ℝ) =
      (replacement - value trigger) / (Fintype.card X : ℝ) := by
    field_simp [hcardR]
    ring
  rw [hdiff, abs_div]
  have hcardPos : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hcard
  rw [abs_of_pos hcardPos]
  have hM : 0 ≤ M := (abs_nonneg replacement).trans hreplacement
  have hnum : |replacement - value trigger| ≤ 2 * M := by
    calc
      |replacement - value trigger| ≤ |replacement| + |value trigger| :=
        abs_sub _ _
      _ ≤ M + M := add_le_add hreplacement (hvalue trigger)
      _ = 2 * M := by ring
  exact div_le_div_of_nonneg_right hnum hcardPos.le

/-- A fixed number of one-coordinate defects remains `O(d⁻¹)` by
telescoping. -/
theorem fixed_trigger_steps_bound
    (sequence : ℕ → ℝ) (steps : ℕ) (M d : ℝ)
    (hstep : ∀ n < steps, |sequence (n + 1) - sequence n| ≤ 2 * M / d) :
    |sequence steps - sequence 0| ≤ steps * (2 * M / d) := by
  induction steps with
  | zero => simp
  | succ n ih =>
      have hlast := hstep n (Nat.lt_succ_self n)
      have hprev : ∀ k < n, |sequence (k + 1) - sequence k| ≤ 2 * M / d := by
        intro k hk
        exact hstep k (hk.trans (Nat.lt_succ_self n))
      have hind := ih hprev
      calc
        |sequence (n + 1) - sequence 0| ≤
            |sequence (n + 1) - sequence n| + |sequence n - sequence 0| := by
          rw [show sequence (n + 1) - sequence 0 =
              (sequence (n + 1) - sequence n) +
                (sequence n - sequence 0) by ring]
          exact abs_add_le _ _
        _ ≤ 2 * M / d + n * (2 * M / d) := add_le_add hlast hind
        _ = (n + 1 : ℕ) * (2 * M / d) := by
          push_cast
          ring

/-- Complete trigger-defect package: one random triggering branch changes a
bounded normalized empirical observable by `O(d⁻¹)`, and any fixed number
of such transitions has the same order. -/
theorem trigger_defect_coefficient
    {X : Type*} [Fintype X] [DecidableEq X]
    (value : X → ℝ) (trigger : X) (replacement M : ℝ)
    (hcard : 0 < Fintype.card X)
    (hvalue : ∀ i, |value i| ≤ M) (hreplacement : |replacement| ≤ M) :
    (|normalizedEmpirical (Function.update value trigger replacement) -
        normalizedEmpirical value| ≤
      2 * M / Fintype.card X) ∧
    (∀ (sequence : ℕ → ℝ) (steps : ℕ),
      (∀ n < steps,
        |sequence (n + 1) - sequence n| ≤ 2 * M / Fintype.card X) →
      |sequence steps - sequence 0| ≤
        steps * (2 * M / Fintype.card X)) := by
  refine ⟨single_trigger_normalizedEmpirical_bound value trigger replacement M hcard
    hvalue hreplacement, ?_⟩
  intro sequence steps hstep
  exact fixed_trigger_steps_bound sequence steps M (Fintype.card X) hstep

end LocalMemoryBounds
end Renewal
