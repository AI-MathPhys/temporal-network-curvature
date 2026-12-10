import Mathlib

/-!
# Multiplicity-Spectrum Representation (Lemma `lem:rank_response` & Theorem `thm:spectrum`)

This module formalizes the exact discrete summation-by-parts (Abel) decomposition
of local response efficiency across arbitrary finite and countably-supported
temporal-network contact ensembles, with no requirement of equal contact volume.

Main results proved with zero `sorry`:
* `pointwise_abel_finset` & `pointwise_abel_tsum`:
  `Ψ c = c * Ψ 1 + ∑ m, Δ²Ψ (m - 1) * (c - m)_+` for every `Ψ` with `Ψ 0 = 0`.
* `marginal_response_representation` (Lemma `lem:rank_response`):
  `e_Ψ^X = ∑ r ≥ 1, ΔΨ (r - 1) * P(R_X = r)`.
* `multiplicity_spectrum_representation` & `multiplicity_spectrum_difference`
  (Theorem `thm:spectrum`):
  `e_Ψ^X = Ψ 1 + ∑' m, Δ²Ψ m * L_X (m + 1)` and
  `e_Ψ^X - e_Ψ^Y = ∑' m, Δ²Ψ m * (L_X (m + 1) - L_Y (m + 1))`
  for finite ensembles and for infinite ensembles under the explicit integrability
  assumption `∑' m, |Δ²Ψ m| * L_X (m + 1) < ∞`.
* `nonneg_concave_second_diff_summable`: nonnegative concave kernels with `Ψ 0 = 0`
  have `∑' m, |Δ²Ψ m| ≤ Ψ 1`, so integrability holds automatically.
* `oscillatory_kernel_second_diff_sum`: bounded oscillatory kernel `Ψ(c) = 1_{c odd}`
  has `|Δ²Ψ m| = 2` for all `m`, and `2 * ∑' m, (c - (m + 1))_+ = c * (c - 1)`,
  explaining why boundedness alone does not imply the integrability condition.
-/

namespace Curvature

open scoped BigOperators
open Finset

/-- First forward difference `ΔΨ(u) = Ψ(u + 1) - Ψ(u)`. -/
def fwdDiff (Ψ : ℕ → ℝ) (u : ℕ) : ℝ :=
  Ψ (u + 1) - Ψ u

/-- Second forward difference (discrete curvature) `Δ²Ψ(u) = Ψ(u + 2) - 2Ψ(u + 1) + Ψ(u)`. -/
def secondDiff (Ψ : ℕ → ℝ) (u : ℕ) : ℝ :=
  fwdDiff Ψ (u + 1) - fwdDiff Ψ u

lemma secondDiff_eq (Ψ : ℕ → ℝ) (u : ℕ) :
    secondDiff Ψ u = Ψ (u + 2) - 2 * Ψ (u + 1) + Ψ u := by
  simp only [secondDiff, fwdDiff]
  ring

/-- Positive excess `(c - m)_+` as a real number (using natural truncation). -/
def posExcess (c m : ℕ) : ℝ :=
  ((c - m : ℕ) : ℝ)

lemma posExcess_eq_zero_of_le {c m : ℕ} (h : c ≤ m) : posExcess c m = 0 := by
  simp [posExcess, Nat.sub_eq_zero_of_le h]

lemma posExcess_succ (c m : ℕ) :
    posExcess (c + 1) (m + 1) = posExcess c m := by
  simp [posExcess]

/-- Telescoping identity: `Ψ c = ∑ r ∈ range c, ΔΨ r` when `Ψ 0 = 0`. -/
theorem sum_fwdDiff_eq (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    ∑ r ∈ Finset.range c, fwdDiff Ψ r = Ψ c := by
  induction c with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fwdDiff]
    ring

/-- Telescoping identity for first differences: `ΔΨ u = Ψ 1 + ∑ m ∈ range u, Δ²Ψ m`. -/
theorem fwdDiff_eq_sum_secondDiff (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (u : ℕ) :
    fwdDiff Ψ u = Ψ 1 + ∑ m ∈ Finset.range u, secondDiff Ψ m := by
  induction u with
  | zero => simp [fwdDiff, h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, secondDiff]
    ring

/-- Pointwise Abel summation-by-parts identity on a finite range `0 .. c - 1`:
`Ψ c = c * Ψ 1 + ∑ m ∈ range c, Δ²Ψ m * (c - (m + 1))_+`. -/
theorem pointwise_abel_finset (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑ m ∈ Finset.range c, secondDiff Ψ m * posExcess c (m + 1) := by
  induction c with
  | zero => simp [h0]
  | succ k ih =>
    have hstep : Ψ (k + 1) = Ψ k + fwdDiff Ψ k := by
      simp only [fwdDiff]; ring
    rw [hstep, ih, fwdDiff_eq_sum_secondDiff Ψ h0 k]
    rw [Finset.sum_range_succ]
    have hlast : posExcess (k + 1) (k + 1) = 0 := posExcess_eq_zero_of_le le_rfl
    rw [hlast, mul_zero, add_zero]
    have hdiff : ∀ m ∈ Finset.range k,
        secondDiff Ψ m * posExcess (k + 1) (m + 1) =
          secondDiff Ψ m * posExcess k (m + 1) + secondDiff Ψ m := by
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hle : m + 1 ≤ k := hmk
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      simp only [posExcess, hsub, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
    push_cast
    ring

/-- Pointwise Abel identity extended to any upper cutoff `M ≥ c`. -/
theorem pointwise_abel_finset_of_le (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) {c M : ℕ} (hM : c ≤ M) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑ m ∈ Finset.range M, secondDiff Ψ m * posExcess c (m + 1) := by
  rw [pointwise_abel_finset Ψ h0 c]
  congr 1
  apply Finset.sum_subset (Finset.range_mono hM)
  intro m _ hmc
  have hge : c ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hmc)
  rw [posExcess_eq_zero_of_le (Nat.le_succ_of_le hge), mul_zero]

/-- Pointwise Abel identity as an infinite sum (`tsum`), valid unconditionally because
only finitely many terms `(c - (m + 1))_+` are nonzero. -/
theorem pointwise_abel_tsum (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑' m : ℕ, secondDiff Ψ m * posExcess c (m + 1) := by
  rw [pointwise_abel_finset Ψ h0 c]
  congr 1
  symm
  apply tsum_eq_sum
  intro m hm
  have hge : c ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
  rw [posExcess_eq_zero_of_le (Nat.le_succ_of_le hge), mul_zero]

/-! ### Finite Temporal-Network Contact Ensembles -/

/-- A finite weighted ensemble of partner-tie contact multiplicities `c_j ∈ ℕ`.
Each entry `j : ι` carries a nonnegative ensemble weight `w j` (e.g., `1 / |Ω|` for uniform
averaging over windows/realizations) and an integer contact count `c j`, with positive total
weighted contact volume `∑ j, w j * c j > 0`. -/
structure FiniteContactEnsemble (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  count : ι → ℕ
  weight_nonneg : ∀ j, 0 ≤ weight j
  totalVolume_pos : 0 < ∑ j : ι, weight j * (count j : ℝ)

namespace FiniteContactEnsemble

variable {ι : Type*} [Fintype ι] (E : FiniteContactEnsemble ι)

/-- Mean / total weighted contact volume `M_E = ∑ j, w_j * c_j`. -/
def totalVolume : ℝ :=
  ∑ j : ι, E.weight j * (E.count j : ℝ)

lemma totalVolume_ne_zero : E.totalVolume ≠ 0 :=
  ne_of_gt E.totalVolume_pos

/-- Mean local response per contact `e_Ψ^E = (∑ j, w_j Ψ(c_j)) / M_E`. -/
noncomputable def responsePerContact (Ψ : ℕ → ℝ) : ℝ :=
  (∑ j : ι, E.weight j * Ψ (E.count j)) / E.totalVolume

/-- Normalized efficiency `η_Ψ^E = e_Ψ^E / p_ref`. -/
noncomputable def efficiency (Ψ : ℕ → ℝ) (p_ref : ℝ) : ℝ :=
  E.responsePerContact Ψ / p_ref

/-- Pooled rank PMF `P(R_E = r)` for rank `r ≥ 1` (indexed by `r0 = r - 1 : ℕ`):
fraction of contacts that are the `(r0 + 1)`-th contact on their tie. -/
noncomputable def rankPMF (r0 : ℕ) : ℝ :=
  (∑ j : ι, E.weight j * if r0 < E.count j then (1 : ℝ) else 0) / E.totalVolume

/-- Normalized multiplicity tail spectrum `L_E(m) = P(R_E > m) = (∑ j, w_j (c_j - m)_+) / M_E`. -/
noncomputable def rankTail (m : ℕ) : ℝ :=
  (∑ j : ι, E.weight j * posExcess (E.count j) m) / E.totalVolume

lemma rankTail_nonneg (m : ℕ) : 0 ≤ E.rankTail m := by
  unfold rankTail
  apply div_nonneg _ (le_of_lt E.totalVolume_pos)
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (E.weight_nonneg j) (Nat.cast_nonneg _)

lemma rankTail_le_one (m : ℕ) : E.rankTail m ≤ 1 := by
  unfold rankTail totalVolume
  rw [div_le_one E.totalVolume_pos]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (E.weight_nonneg j)
  unfold posExcess
  exact_mod_cast Nat.sub_le (E.count j) m

lemma rankTail_zero : E.rankTail 0 = 1 := by
  unfold rankTail posExcess totalVolume
  simp [ne_of_gt E.totalVolume_pos]

lemma rankTail_antitone : Antitone E.rankTail := by
  intro m₁ m₂ hm
  unfold rankTail
  apply div_le_div_of_nonneg_right _ (le_of_lt E.totalVolume_pos)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (E.weight_nonneg j)
  unfold posExcess
  exact_mod_cast Nat.sub_le_sub_left hm (E.count j)

/-- Maximum multiplicity attained in the finite ensemble. -/
def maxCount : ℕ :=
  Finset.univ.sup E.count

lemma count_le_maxCount (j : ι) : E.count j ≤ E.maxCount :=
  Finset.le_sup (Finset.mem_univ j)

lemma rankTail_eq_zero_of_ge_maxCount {m : ℕ} (hm : E.maxCount ≤ m) : E.rankTail m = 0 := by
  unfold rankTail
  have hsum : ∑ j : ι, E.weight j * posExcess (E.count j) m = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [posExcess_eq_zero_of_le (le_trans (E.count_le_maxCount j) hm), mul_zero]
  rw [hsum, zero_div]

lemma rankPMF_eq_zero_of_ge_maxCount {r0 : ℕ} (hr : E.maxCount ≤ r0) : E.rankPMF r0 = 0 := by
  unfold rankPMF
  have hsum : ∑ j : ι, E.weight j * (if r0 < E.count j then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ (r0 < E.count j) := Nat.not_lt.mpr (le_trans (E.count_le_maxCount j) hr)
    simp [hnot]
  rw [hsum, zero_div]

/-- Relationship between the rank PMF and tail spectrum:
`L_E(m) = ∑ r0 ≥ m, P(R_E = r0 + 1)` (finite support). -/
theorem rankTail_eq_sum_rankPMF (m : ℕ) :
    E.rankTail m = ∑ r0 ∈ Finset.Ico m E.maxCount, E.rankPMF r0 := by
  unfold rankTail rankPMF
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  have hcard :
      ∑ r0 ∈ Finset.Ico m E.maxCount, (if r0 < E.count j then (1 : ℝ) else 0) =
        ((Finset.Ico m (E.count j)).card : ℝ) := by
    have hsub : Finset.Ico m (E.count j) ⊆ Finset.Ico m E.maxCount :=
      Finset.Ico_subset_Ico_right (E.count_le_maxCount j)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico m E.maxCount).filter (fun r0 => r0 < E.count j) =
        Finset.Ico m (E.count j) := by
      ext r0
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hm, _⟩, hlt⟩; exact ⟨hm, hlt⟩
      · rintro ⟨hm, hlt⟩; exact ⟨⟨hm, lt_of_lt_of_le hlt (E.count_le_maxCount j)⟩, hlt⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, Nat.card_Ico, posExcess]

/-- **Lemma (`lem:rank_response` — Marginal-response representation).**
For any response kernel with `Ψ(0) = 0`,
`e_Ψ^E = ∑' r0, ΔΨ(r0) * P(R_E = r0 + 1) = E[ΔΨ(R_E - 1)]`. -/
theorem marginal_response_representation (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) :
    E.responsePerContact Ψ = ∑' r0 : ℕ, fwdDiff Ψ r0 * E.rankPMF r0 := by
  have htsum : ∑' r0 : ℕ, fwdDiff Ψ r0 * E.rankPMF r0 =
      ∑ r0 ∈ Finset.range E.maxCount, fwdDiff Ψ r0 * E.rankPMF r0 := by
    apply tsum_eq_sum
    intro r0 hr0
    have hge : E.maxCount ≤ r0 := Nat.not_lt.mp (by simpa [Finset.mem_range] using hr0)
    rw [E.rankPMF_eq_zero_of_ge_maxCount hge, mul_zero]
  rw [htsum]
  unfold responsePerContact rankPMF
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hinner :
      ∑ r0 ∈ Finset.range E.maxCount,
        fwdDiff Ψ r0 * (E.weight j * if r0 < E.count j then (1 : ℝ) else 0) =
      E.weight j * ∑ r0 ∈ Finset.range (E.count j), fwdDiff Ψ r0 := by
    rw [Finset.mul_sum]
    have hsub : Finset.range (E.count j) ⊆ Finset.range E.maxCount :=
      Finset.range_mono (E.count_le_maxCount j)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro r0 hr0
      have hlt : r0 < E.count j := Finset.mem_range.mp hr0
      simp only [hlt, ite_true, mul_one]
      ring
    · intro r0 _ hnot
      have hge : E.count j ≤ r0 := Nat.not_lt.mp (by simpa [Finset.mem_range] using hnot)
      have hnlt : ¬ r0 < E.count j := Nat.not_lt.mpr hge
      simp [hnlt]
  rw [hinner, sum_fwdDiff_eq Ψ h0 (E.count j)]

/-- **Theorem (`thm:spectrum`, part 1 — Multiplicity-spectrum representation).**
For any response kernel with `Ψ(0) = 0`,
`e_Ψ^E = Ψ(1) + ∑' m, Δ²Ψ(m) * L_E(m + 1)`. -/
theorem multiplicity_spectrum_representation (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) :
    E.responsePerContact Ψ = Ψ 1 + ∑' m : ℕ, secondDiff Ψ m * E.rankTail (m + 1) := by
  have htsum : ∑' m : ℕ, secondDiff Ψ m * E.rankTail (m + 1) =
      ∑ m ∈ Finset.range E.maxCount, secondDiff Ψ m * E.rankTail (m + 1) := by
    apply tsum_eq_sum
    intro m hm
    have hge : E.maxCount ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
    rw [E.rankTail_eq_zero_of_ge_maxCount (Nat.le_succ_of_le hge), mul_zero]
  rw [htsum]
  unfold responsePerContact rankTail
  have hvol : E.totalVolume ≠ 0 := E.totalVolume_ne_zero
  -- Rewrite numerator via pointwise Abel identity
  have hnum :
      ∑ j : ι, E.weight j * Ψ (E.count j) =
        E.totalVolume * Ψ 1 +
          ∑ m ∈ Finset.range E.maxCount,
            secondDiff Ψ m * (∑ j : ι, E.weight j * posExcess (E.count j) (m + 1)) := by
    calc
      ∑ j : ι, E.weight j * Ψ (E.count j)
          = ∑ j : ι, E.weight j *
              ((E.count j : ℝ) * Ψ 1 +
                ∑ m ∈ Finset.range E.maxCount,
                  secondDiff Ψ m * posExcess (E.count j) (m + 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [pointwise_abel_finset_of_le Ψ h0 (E.count_le_maxCount j)]
      _ = (∑ j : ι, E.weight j * ((E.count j : ℝ) * Ψ 1)) +
            ∑ j : ι, E.weight j *
              (∑ m ∈ Finset.range E.maxCount,
                secondDiff Ψ m * posExcess (E.count j) (m + 1)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
      _ = E.totalVolume * Ψ 1 +
            ∑ m ∈ Finset.range E.maxCount,
              secondDiff Ψ m * (∑ j : ι, E.weight j * posExcess (E.count j) (m + 1)) := by
            congr 1
            · unfold totalVolume
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _; ring
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro m _
              apply Finset.sum_congr rfl
              intro j _; ring
  rw [hnum, add_div, mul_div_cancel_left₀ _ hvol]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_div_assoc]

/-- **Theorem (`thm:spectrum`, part 2 — Cross-ensemble curvature difference identity).**
No equality of total contact volume between ensembles `X` and `Y` is required. -/
theorem multiplicity_spectrum_difference
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) :
    X.responsePerContact Ψ - Y.responsePerContact Ψ =
      ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) := by
  rw [X.multiplicity_spectrum_representation Ψ h0, Y.multiplicity_spectrum_representation Ψ h0]
  have hX : Summable (fun m : ℕ => secondDiff Ψ m * X.rankTail (m + 1)) := by
    apply summable_of_ne_finset_zero (s := Finset.range X.maxCount)
    intro m hm
    have hge : X.maxCount ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
    rw [X.rankTail_eq_zero_of_ge_maxCount (Nat.le_succ_of_le hge), mul_zero]
  have hY : Summable (fun m : ℕ => secondDiff Ψ m * Y.rankTail (m + 1)) := by
    apply summable_of_ne_finset_zero (s := Finset.range Y.maxCount)
    intro m hm
    have hge : Y.maxCount ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
    rw [Y.rankTail_eq_zero_of_ge_maxCount (Nat.le_succ_of_le hge), mul_zero]
  have hsub :
      (Ψ 1 + ∑' m, secondDiff Ψ m * X.rankTail (m + 1)) -
        (Ψ 1 + ∑' m, secondDiff Ψ m * Y.rankTail (m + 1)) =
      (∑' m, secondDiff Ψ m * X.rankTail (m + 1)) -
        (∑' m, secondDiff Ψ m * Y.rankTail (m + 1)) := by ring
  rw [hsub, ← hX.tsum_sub hY]
  congr 1; ext m; ring

/-- Normalized-efficiency version: `p_ref * (η_Ψ^X - η_Ψ^Y) = ∑' m, Δ²Ψ(m) * (L_X(m+1) - L_Y(m+1))`. -/
theorem multiplicity_spectrum_efficiency_difference
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) {p_ref : ℝ} (hp : p_ref ≠ 0) :
    p_ref * (X.efficiency Ψ p_ref - Y.efficiency Ψ p_ref) =
      ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) := by
  have h1 : p_ref * (X.efficiency Ψ p_ref - Y.efficiency Ψ p_ref) =
      X.responsePerContact Ψ - Y.responsePerContact Ψ := by
    unfold efficiency
    field_simp [hp]
  rw [h1]
  exact multiplicity_spectrum_difference X Y Ψ h0

end FiniteContactEnsemble

/-! ### Countably-Infinite Ensemble Extension (`thm:spectrum` with Explicit Integrability) -/

/-- A countably-supported contact-multiplicity ensemble defined by nonnegative weights
`w c ≥ 0` on contact multiplicities `c : ℕ`, with finite positive mean volume
`M = ∑' c, w c * c ∈ (0, ∞)`. -/
structure CountableContactEnsemble where
  weight : ℕ → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  summable_volume : Summable (fun c : ℕ => weight c * (c : ℝ))
  totalVolume_pos : 0 < ∑' c : ℕ, weight c * (c : ℝ)

namespace CountableContactEnsemble

variable (E : CountableContactEnsemble)

noncomputable def totalVolume : ℝ :=
  ∑' c : ℕ, E.weight c * (c : ℝ)

noncomputable def rankTail (m : ℕ) : ℝ :=
  (∑' c : ℕ, E.weight c * posExcess c m) / E.totalVolume

lemma summable_excess (m : ℕ) : Summable (fun c : ℕ => E.weight c * posExcess c m) := by
  refine Summable.of_nonneg_of_le (fun c => mul_nonneg (E.weight_nonneg c) (Nat.cast_nonneg _))
    (fun c => ?_) E.summable_volume
  apply mul_le_mul_of_nonneg_left _ (E.weight_nonneg c)
  unfold posExcess
  exact_mod_cast Nat.sub_le c m

lemma rankTail_nonneg (m : ℕ) : 0 ≤ E.rankTail m :=
  div_nonneg (tsum_nonneg fun c => mul_nonneg (E.weight_nonneg c) (Nat.cast_nonneg _))
    (le_of_lt E.totalVolume_pos)

lemma rankTail_le_one (m : ℕ) : E.rankTail m ≤ 1 := by
  unfold rankTail totalVolume
  rw [div_le_one E.totalVolume_pos]
  exact (E.summable_excess m).tsum_le_tsum (fun c =>
    mul_le_mul_of_nonneg_left (by unfold posExcess; exact_mod_cast Nat.sub_le c m) (E.weight_nonneg c))
    E.summable_volume

/-- **Countably-infinite Theorem (`thm:spectrum`) under the explicit integrability condition**
`∑' m, |Δ²Ψ m| * L_E (m + 1) < ∞`. Uses Fubini/Tonelli for `tsum` (`tsum_comm'`). -/
theorem multiplicity_spectrum_representation_countable
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0)
    (hint : Summable (fun m : ℕ => |secondDiff Ψ m| * E.rankTail (m + 1))) :
    (∑' c : ℕ, E.weight c * Ψ c) / E.totalVolume =
      Ψ 1 + ∑' m : ℕ, secondDiff Ψ m * E.rankTail (m + 1) := by
  have hvol_pos : 0 < E.totalVolume := E.totalVolume_pos
  have hvol_ne : E.totalVolume ≠ 0 := ne_of_gt hvol_pos
  have hint_num : Summable (fun m : ℕ => |secondDiff Ψ m| * ∑' c, E.weight c * posExcess c (m + 1)) := by
    have hmul := hint.mul_right E.totalVolume
    refine hmul.congr fun m => ?_
    unfold rankTail
    field_simp [hvol_ne]
  let f : ℕ → ℕ → ℝ := fun c m => E.weight c * (secondDiff Ψ m * posExcess c (m + 1))
  have hf_row : ∀ c, Summable (fun m => ‖f c m‖) := fun c => by
    apply summable_of_ne_finset_zero (s := Finset.range c)
    intro m hm
    have hge : c ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
    simp [f, posExcess_eq_zero_of_le (Nat.le_succ_of_le hge)]
  have hf_col : ∀ m, Summable (fun c => ‖f c m‖) := fun m => by
    have h := (E.summable_excess (m + 1)).mul_left |secondDiff Ψ m|
    refine h.congr fun c => ?_
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (E.weight_nonneg c),
      abs_of_nonneg (show 0 ≤ posExcess c (m + 1) from Nat.cast_nonneg _)]
    ring
  have hf_col_sum : Summable (fun m => ∑' c, ‖f c m‖) := by
    refine hint_num.congr fun m => ?_
    rw [← tsum_mul_left]
    congr 1; ext c
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (E.weight_nonneg c),
      abs_of_nonneg (show 0 ≤ posExcess c (m + 1) from Nat.cast_nonneg _)]
    ring
  have hf_swap_norm : Summable (Function.uncurry (fun m c => ‖f c m‖)) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖f p.2 p.1‖) (fun _ => norm_nonneg _)).mpr
      ⟨hf_col, hf_col_sum⟩
  have hf_prod_norm : Summable (Function.uncurry (fun c m => ‖f c m‖)) := by
    have h := hf_swap_norm.comp_injective Prod.swap_injective
    simpa [Function.comp_def, Function.uncurry] using h
  have hf_prod : Summable (Function.uncurry f) :=
    hf_prod_norm.of_norm
  have hcomm : ∑' c, ∑' m, f c m = ∑' m, ∑' c, f c m :=
    (Summable.tsum_comm' hf_prod (fun c => (hf_row c).of_norm) (fun m => (hf_col m).of_norm)).symm
  have hrow_summable : Summable (fun c => ∑' m, f c m) := by
    have h1 := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖f p.1 p.2‖) (fun _ => norm_nonneg _)).mp hf_prod_norm
    refine Summable.of_norm_bounded (g := fun c => ∑' m, ‖f c m‖) h1.2 fun c => ?_
    exact norm_tsum_le_tsum_norm (hf_row c)
  have hsplit : ∀ c, E.weight c * Ψ c =
      (E.weight c * (c : ℝ)) * Ψ 1 + ∑' m, f c m := by
    intro c
    rw [pointwise_abel_tsum Ψ h0 c, mul_add, ← tsum_mul_left]
    congr 1; ring
  have hnum_eq : ∑' c, E.weight c * Ψ c =
      E.totalVolume * Ψ 1 + ∑' m, secondDiff Ψ m * (∑' c, E.weight c * posExcess c (m + 1)) := by
    calc
      ∑' c, E.weight c * Ψ c
          = ∑' c, ((E.weight c * (c : ℝ)) * Ψ 1 + ∑' m, f c m) := by
            congr 1; ext c; exact hsplit c
      _ = (∑' c, (E.weight c * (c : ℝ)) * Ψ 1) + ∑' c, ∑' m, f c m :=
            (E.summable_volume.mul_right (Ψ 1)).tsum_add hrow_summable
      _ = E.totalVolume * Ψ 1 + ∑' m, ∑' c, f c m := by
            rw [tsum_mul_right, hcomm]; rfl
      _ = E.totalVolume * Ψ 1 +
            ∑' m, secondDiff Ψ m * (∑' c, E.weight c * posExcess c (m + 1)) := by
            congr 1; congr 1; ext m
            rw [← tsum_mul_left]
            congr 1; ext c; simp only [f]; ring
  rw [hnum_eq, add_div, mul_div_cancel_left₀ _ hvol_ne]
  congr 1
  rw [← tsum_div_const]
  congr 1; ext m
  unfold rankTail
  ring

end CountableContactEnsemble

/-! ### Scope of the Integrability Assumption (Concave Automaticity vs. Oscillatory Counterexample) -/

/-- For any nonnegative concave kernel (`Ψ c ≥ 0`, `Ψ 0 = 0`, `Δ²Ψ u ≤ 0`), the partial sums
of `|Δ²Ψ m|` are bounded above by `Ψ 1`, so `∑' m, |Δ²Ψ m| ≤ Ψ 1` and the integrability
condition of Theorem `thm:spectrum` holds automatically for every ensemble. -/
theorem nonneg_concave_second_diff_summable
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (hnonneg : ∀ c, 0 ≤ Ψ c) (hconc : ∀ u, secondDiff Ψ u ≤ 0) :
    Summable (fun m : ℕ => |secondDiff Ψ m|) ∧ ∑' m : ℕ, |secondDiff Ψ m| ≤ Ψ 1 := by
  -- First prove ΔΨ u ≥ 0 for all u (otherwise Ψ would eventually become negative)
  have hfwd_antitone : Antitone (fwdDiff Ψ) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hk := hconc k
      simp only [secondDiff] at hk
      linarith
  have hfwd_nonneg : ∀ u, 0 ≤ fwdDiff Ψ u := by
    intro u
    by_contra hlt
    push Not at hlt
    -- For every k ≥ u, ΔΨ k ≤ ΔΨ u < 0, so Ψ(u + n) ≤ Ψ u + n * ΔΨ u → -∞
    have hbound : ∀ n : ℕ, Ψ (u + n) ≤ Ψ u + (n : ℝ) * fwdDiff Ψ u := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : fwdDiff Ψ (u + k) ≤ fwdDiff Ψ u := hfwd_antitone (Nat.le_add_right u k)
        have hrec : Ψ (u + (k + 1)) = Ψ (u + k) + fwdDiff Ψ (u + k) := by
          rw [← Nat.add_assoc]; simp only [fwdDiff]; ring
        rw [hrec]
        push_cast
        linarith
    -- Pick natural n > Ψ u / (-fwdDiff Ψ u)
    have hpos : 0 < -fwdDiff Ψ u := neg_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (Ψ u / (-fwdDiff Ψ u))
    have hneg : Ψ u + (n : ℝ) * fwdDiff Ψ u < 0 := by
      have h1 : Ψ u < (n : ℝ) * (-fwdDiff Ψ u) := (div_lt_iff₀ hpos).mp hn
      linarith
    have hcontra := hnonneg (u + n)
    linarith [hbound n]
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, |secondDiff Ψ m| ≤ Ψ 1 := by
    intro N
    have heq : ∑ m ∈ Finset.range N, |secondDiff Ψ m| = Ψ 1 - fwdDiff Ψ N := by
      have hrew : ∀ m ∈ Finset.range N, |secondDiff Ψ m| = -secondDiff Ψ m :=
        fun m _ => abs_of_nonpos (hconc m)
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib]
      have htel := fwdDiff_eq_sum_secondDiff Ψ h0 N
      linarith
    rw [heq]
    linarith [hfwd_nonneg N]
  have hsum : Summable (fun m : ℕ => |secondDiff Ψ m|) :=
    summable_of_sum_range_le (fun m => abs_nonneg _) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Bounded oscillatory kernel `Ψ_odd(c) = 1_{c odd}`: bounded in `[0, 1]`, yet
`|Δ²Ψ_odd(m)| = 2` for every `m` and `2 * ∑' m, (c - (m+1))_+ = c * (c - 1)`. -/
def oscillatoryKernel (c : ℕ) : ℝ :=
  if c % 2 = 1 then 1 else 0

lemma oscillatoryKernel_zero : oscillatoryKernel 0 = 0 := by
  simp [oscillatoryKernel]

lemma oscillatoryKernel_abs_secondDiff (m : ℕ) :
    |secondDiff oscillatoryKernel m| = 2 := by
  rw [secondDiff_eq]
  unfold oscillatoryKernel
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have h1 : (m + 1) % 2 = 1 := by omega
    have h2 : (m + 2) % 2 = 0 := by omega
    simp [hm, h1, h2]
  · have h1 : (m + 1) % 2 = 0 := by omega
    have h2 : (m + 2) % 2 = 1 := by omega
    simp [hm, h1, h2]
    norm_num

/-- Identity `2 * ∑ m ∈ range c, (c - (m + 1))_+ = c * (c - 1)`, matching equation
`2 ∑_{m ≥ 1} L_Z(m) = E[∑_j c_j(c_j - 1)] / E[M]` in the manuscript's integrability audit. -/
theorem two_mul_sum_posExcess (c : ℕ) :
    2 * ∑ m ∈ Finset.range c, posExcess c (m + 1) = (c : ℝ) * ((c : ℝ) - 1) := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, posExcess_eq_zero_of_le le_rfl, add_zero]
    have hrew : ∀ m ∈ Finset.range k, posExcess (k + 1) (m + 1) = posExcess k (m + 1) + 1 := by
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      simp only [posExcess, hsub, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, mul_add, ih]
    push_cast
    ring

end Curvature
