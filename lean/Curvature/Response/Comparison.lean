import Curvature.Response.Spectrum
import Curvature.Response.Contrast

/-! # Instantiating the same spectral comparison for finite and countable ensembles -/
namespace Curvature
open FiniteContactEnsemble

theorem FiniteContactEnsemble.contrast {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : FiniteContactEnsemble ι) (Y : FiniteContactEnsemble κ) :
    IsSpectralContrast (fun k => X.rankTail k - Y.rankTail k)
      (fun Ψ => X.responsePerContact Ψ - Y.responsePerContact Ψ) :=
  fun Ψ hc => multiplicity_spectrum_difference X Y Ψ hc.1

/-- Equation (`eq:supp_capacity`): for every integer capacity `K ≥ 1`,
`e_{Ψ_K}^E = 1 - L_E(K)`. -/
theorem capacity_clipping_efficiency
    {ι : Type*} [Fintype ι] (E : FiniteContactEnsemble ι) {K : ℕ} (hK : 1 ≤ K) :
    E.responsePerContact (capacityKernel K) = 1 - E.rankTail K := by
  rw [E.multiplicity_spectrum_representation (capacityKernel K) (capacityKernel_zero K)]
  rw [capacityKernel_one hK, capacity_series E.rankTail hK, sub_eq_add_neg]

/-- **Theorem (`thm:ordering` — Necessary-and-sufficient multiplicity ordering).**
First-order stochastic dominance `L_X(m) ≥ L_Y(m)` for all `m ≥ 1` holds if and only if
`e_Ψ^X ≤ e_Ψ^Y` for every admissible nonnegative concave response kernel `Ψ`. -/
theorem multiplicity_ordering_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
      (∀ Ψ : ℕ → ℝ, IsConcaveResponse Ψ → X.responsePerContact Ψ ≤ Y.responsePerContact Ψ) := by
  simpa only [sub_nonneg, sub_nonpos] using (X.contrast Y).ordering

/-- Normalized-efficiency form of Theorem `thm:ordering` for any common positive `p_ref`. -/
theorem multiplicity_ordering_efficiency_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
      (∀ Ψ : ℕ → ℝ, IsConcaveResponse Ψ → ∀ p_ref : ℝ, 0 < p_ref →
        X.efficiency Ψ p_ref ≤ Y.efficiency Ψ p_ref) := by
  rw [multiplicity_ordering_iff X Y]
  constructor
  · intro h Ψ hΨ p_ref hp
    exact div_le_div_of_nonneg_right (h Ψ hΨ) (le_of_lt hp)
  · intro h Ψ hΨ
    have h1 := h Ψ hΨ 1 one_pos
    simpa [efficiency] using h1

/-- **Corollary (Crossing spectra).**
If `L_X(K₁) > L_Y(K₁)` and `L_X(K₂) < L_Y(K₂)` for two positive capacities `K₁, K₂ ≥ 1`,
then the two admissible concave kernels `Ψ_{K₁}` and `Ψ_{K₂}` produce opposite strict
efficiency orderings. -/
theorem crossing_spectra_opposite_orderings
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (h1 : Y.rankTail K₁ < X.rankTail K₁) (h2 : X.rankTail K₂ < Y.rankTail K₂) :
    IsConcaveResponse (capacityKernel K₁) ∧
    IsConcaveResponse (capacityKernel K₂) ∧
    X.responsePerContact (capacityKernel K₁) < Y.responsePerContact (capacityKernel K₁) ∧
    Y.responsePerContact (capacityKernel K₂) < X.responsePerContact (capacityKernel K₂) := by
  refine ⟨capacityKernel_isConcave hK₁, capacityKernel_isConcave hK₂, ?_⟩
  simpa only [sub_neg, sub_pos] using
    (X.contrast Y).crossing hK₁ hK₂ (sub_pos.mpr h1) (sub_neg.mpr h2)

/-- Equal rank-tail spectra imply identical local response per contact for every kernel
with `Ψ(0) = 0`, even when total contact volumes differ. -/
theorem equal_spectra_equal_response
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    (heq : ∀ m : ℕ, 1 ≤ m → X.rankTail m = Y.rankTail m)
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) :
    X.responsePerContact Ψ = Y.responsePerContact Ψ := by
  have hdiff := multiplicity_spectrum_difference X Y Ψ h0
  have hzero : ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) = 0 := by
    have hpt : ∀ m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) = 0 := fun m => by
      rw [heq (m + 1) (Nat.succ_pos m), sub_self, mul_zero]
    simp [hpt]
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem response_sensitivity_iff (X : FiniteContactEnsemble ι)
    (Y : FiniteContactEnsemble κ) (r : ℝ) :
    (∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
      |X.responsePerContact Ψ - Y.responsePerContact Ψ| ≤ r) ↔
    (∀ k : ℕ, 1 ≤ k → |X.rankTail k - Y.rankTail k| ≤ r) :=
  spectral_sensitivity_iff (fun k => X.rankTail k - Y.rankTail k)
    (fun Ψ => X.responsePerContact Ψ - Y.responsePerContact Ψ)
    (fun Ψ h _ => multiplicity_spectrum_difference X Y Ψ h.1) r

namespace CountableContactEnsemble

private lemma tail_integrable (X : CountableContactEnsemble) {Ψ : ℕ → ℝ}
    (hc : IsConcaveResponse Ψ) :
    Summable (fun m : ℕ => |secondDiff Ψ m| * X.rankTail (m + 1)) := by
  have hs := (nonneg_concave_second_diff_summable Ψ hc.1 hc.2.2.1 hc.2.2.2).1
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (abs_nonneg _) (X.rankTail_nonneg _))
    (fun m => mul_le_of_le_one_right (abs_nonneg _) (X.rankTail_le_one _)) hs

theorem response_difference (X Y : CountableContactEnsemble) {Ψ : ℕ → ℝ}
    (hc : IsConcaveResponse Ψ) :
    X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ =
    ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m+1) - Y.rankTail (m+1)) := by
  exact integrable_difference X Y hc.1 (tail_integrable X hc) (tail_integrable Y hc)

theorem contrast (X Y : CountableContactEnsemble) :
    IsSpectralContrast (fun k => X.rankTail k - Y.rankTail k)
      (fun Ψ => X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ) :=
  fun _ hc => response_difference X Y hc

theorem capacity_efficiency (X : CountableContactEnsemble) {k : ℕ} (hk : 1 ≤ k) :
    X.efficiencyPerContact (capacityKernel k) = 1 - X.rankTail k := by
  unfold efficiencyPerContact
  rw [X.multiplicity_spectrum_representation_countable _ (capacityKernel_zero k)
    (tail_integrable X (capacityKernel_isConcave hk)), capacityKernel_one hk]
  rw [capacity_series X.rankTail hk, sub_eq_add_neg]

/-- A.3. Ordered tails and uniform concave response ordering are equivalent. -/
theorem ordering_iff (X Y : CountableContactEnsemble) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
    (∀ Ψ, IsConcaveResponse Ψ → X.efficiencyPerContact Ψ ≤ Y.efficiencyPerContact Ψ) := by
  simpa only [sub_nonneg, sub_nonpos] using (X.contrast Y).ordering

theorem normalized_ordering (X Y : CountableContactEnsemble) :
    (∀ k, 1 ≤ k → Y.rankTail k ≤ X.rankTail k) ↔
    (∀ Ψ, IsConcaveResponse Ψ → ∀ r : ℝ, 0 < r →
      X.efficiencyPerContact Ψ / r ≤ Y.efficiencyPerContact Ψ / r) := by
  rw [ordering_iff]
  exact ⟨fun h Ψ hc _ hr => div_le_div_of_nonneg_right (h Ψ hc) hr.le,
    fun h Ψ hc => by simpa using h Ψ hc 1 one_pos⟩

/-- A.4. The two witnessing capacities reverse the strict comparison. -/
theorem crossing_spectra (X Y : CountableContactEnsemble) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : Y.rankTail i < X.rankTail i) (g : X.rankTail j < Y.rankTail j) :
    X.efficiencyPerContact (capacityKernel i) < Y.efficiencyPerContact (capacityKernel i) ∧
    Y.efficiencyPerContact (capacityKernel j) < X.efficiencyPerContact (capacityKernel j) := by
  simpa only [sub_neg, sub_pos] using
    (X.contrast Y).crossing hi hj (sub_pos.mpr h) (sub_neg.mpr g)

theorem response_equivalence (X Y : CountableContactEnsemble) :
    (∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
      X.efficiencyPerContact Ψ = Y.efficiencyPerContact Ψ) ↔
    (∀ k, 1 ≤ k → X.rankTail k = Y.rankTail k) := by
  simpa only [sub_eq_zero] using (X.contrast Y).agreement

/-- Even for unbounded multiplicity support, a single capacity attains both suprema. -/
theorem response_distance (X Y : CountableContactEnsemble) :
    sSup {t : ℝ | ∃ Ψ, IsConcaveResponse Ψ ∧ Ψ 1 = 1 ∧
      |X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ| = t} =
    sSup {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ |X.rankTail k - Y.rankTail k| = t} := by
  have h := X.rankTail_tendsto_zero.sub Y.rankTail_tendsto_zero
  rw [sub_zero] at h
  obtain ⟨_,_,_,left,right⟩ := (X.contrast Y).attained h
  exact left.csSup_eq.trans right.csSup_eq.symm

end CountableContactEnsemble
end Curvature
