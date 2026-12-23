import Curvature.MultiplicityOrdering

/-! # Sensitivity and decisions under a shared response (A.5 and H.1) -/
namespace Curvature

open Finset FiniteContactEnsemble

/-- A uniform bound on response differences is equivalent to the same bound on
every rank-tail difference. This upper-bound formulation also identifies the
two suprema without requiring a maximizing rank. -/
theorem spectral_sensitivity_iff (d : ℕ → ℝ) (adv : (ℕ → ℝ) → ℝ)
    (hrep : ∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
      adv Ψ = ∑' m : ℕ, secondDiff Ψ m * d (m + 1)) (r : ℝ) :
    (∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 → |adv Ψ| ≤ r) ↔
    (∀ k : ℕ, 1 ≤ k → |d k| ≤ r) := by
  constructor
  · intro h k hk
    have hcap := h (capacityKernel k) (capacityKernel_isConcave hk) (capacityKernel_one hk)
    rw [hrep _ (capacityKernel_isConcave hk) (capacityKernel_one hk)] at hcap
    have he : ∀ m : ℕ, secondDiff (capacityKernel k) m * d (m + 1) =
        if m = k - 1 then -d k else 0 := by
      intro m
      rw [capacityKernel_secondDiff hk]
      by_cases hm : m = k - 1
      · have heq : m + 1 = k := by omega
        rw [if_pos heq, if_pos hm, heq, neg_one_mul]
      · have hne : m + 1 ≠ k := by omega
        simp [hm, hne]
    simp_rw [he] at hcap
    simpa only [tsum_ite_eq, abs_neg] using hcap
  · intro h Ψ hc h1
    rw [hrep _ hc h1]
    obtain ⟨hs, ht⟩ := nonneg_concave_second_diff_summable Ψ hc.1 hc.2.2.1 hc.2.2.2
    have hr : 0 ≤ r := (abs_nonneg _).trans (h 1 le_rfl)
    have hb := hs.mul_right r
    have hle : ∀ m : ℕ, |secondDiff Ψ m * d (m+1)| ≤ |secondDiff Ψ m| * r := by
      intro m
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h (m+1) (Nat.succ_pos m)) (abs_nonneg _)
    have ha := Summable.of_nonneg_of_le (fun m => abs_nonneg _) hle hb
    calc
      _ ≤ ∑' m : ℕ, |secondDiff Ψ m * d (m+1)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun m : ℕ => secondDiff Ψ m * d (m+1)) (by simpa only [Real.norm_eq_abs] using ha)
      _ ≤ ∑' m : ℕ, |secondDiff Ψ m| * r := ha.tsum_le_tsum hle hb
      _ ≤ r := by
        rw [tsum_mul_right]
        exact (mul_le_mul_of_nonneg_right (ht.trans h1.le) hr).trans (one_mul r).le

namespace CountableContactEnsemble

noncomputable def efficiencyPerContact (X : CountableContactEnsemble) (Ψ : ℕ → ℝ) : ℝ :=
  (∑' c : ℕ, X.weight c * Ψ c) / X.totalVolume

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
  have hs (Z : CountableContactEnsemble) :
      Summable (fun m : ℕ => secondDiff Ψ m * Z.rankTail (m+1)) := by
    apply Summable.of_norm
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Z.rankTail_nonneg _)]
    exact tail_integrable Z hc
  unfold efficiencyPerContact
  rw [X.multiplicity_spectrum_representation_countable Ψ hc.1 (tail_integrable X hc),
      Y.multiplicity_spectrum_representation_countable Ψ hc.1 (tail_integrable Y hc),
      add_sub_add_left_eq_sub, ← (hs X).tsum_sub (hs Y)]
  simp_rw [mul_sub]

/-- A.1. The joint contribution of multiplicity c and zero-based rank r
is integrable precisely when the pooled absolute marginal sum is finite. -/
theorem pooled_marginal (X : CountableContactEnsemble) (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0)
    (hint : Summable (fun p : ℕ × ℕ =>
      if p.2 < p.1 then X.weight p.1 * fwdDiff Ψ p.2 else 0)) :
    X.efficiencyPerContact Ψ =
      ∑' r : ℕ, fwdDiff Ψ r * ((∑' c : ℕ, if r < c then X.weight c else 0) /
        X.totalVolume) := by
  let f := fun c r : ℕ => if r < c then X.weight c * fwdDiff Ψ r else 0
  have hf : Summable (Function.uncurry f) := hint
  have row (c : ℕ) : Summable (f c) :=
    hf.comp_injective (i := fun r => (c,r)) (fun _ _ h => congrArg Prod.snd h)
  have col (r : ℕ) : Summable (fun c => f c r) :=
    hf.comp_injective (i := fun c => (c,r)) (fun _ _ h => congrArg Prod.fst h)
  have hrow (c : ℕ) : X.weight c * Ψ c = ∑' r, f c r := by
    rw [tsum_eq_sum (s := range c) (fun r hr => if_neg (by simpa using hr : ¬r < c)),
      ← sum_fwdDiff_eq Ψ h0 c, Finset.mul_sum]
    exact sum_congr rfl (fun r hr => (if_pos (mem_range.mp hr)).symm)
  unfold efficiencyPerContact
  simp_rw [hrow]
  rw [← Summable.tsum_comm' hf row col, ← tsum_div_const]
  refine tsum_congr fun r => ?_
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun c => ?_
  by_cases h : r < c <;> simp [f, h, mul_comm]

theorem capacity_efficiency (X : CountableContactEnsemble) {k : ℕ} (hk : 1 ≤ k) :
    X.efficiencyPerContact (capacityKernel k) = 1 - X.rankTail k := by
  unfold efficiencyPerContact
  rw [X.multiplicity_spectrum_representation_countable _ (capacityKernel_zero k)
    (tail_integrable X (capacityKernel_isConcave hk)), capacityKernel_one hk]
  have hterm : ∀ m : ℕ, secondDiff (capacityKernel k) m * X.rankTail (m+1) =
      if m = k-1 then -X.rankTail k else 0 := by
    intro m
    rw [capacityKernel_secondDiff hk]
    by_cases h : m = k-1
    · have he : m+1 = k := by omega
      rw [if_pos he, if_pos h, he, neg_one_mul]
    · have he : m+1 ≠ k := by omega
      rw [if_neg he, if_neg h, zero_mul]
  simp_rw [hterm]
  rw [tsum_ite_eq, sub_eq_add_neg]

/-- A.3. Ordered tails and uniform concave response ordering are equivalent. -/
theorem ordering_iff (X Y : CountableContactEnsemble) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
    (∀ Ψ, IsConcaveResponse Ψ → X.efficiencyPerContact Ψ ≤ Y.efficiencyPerContact Ψ) := by
  constructor
  · intro h Ψ hc
    rw [← sub_nonpos, response_difference X Y hc]
    exact tsum_nonpos fun m =>
      mul_nonpos_of_nonpos_of_nonneg (hc.2.2.2 m) (sub_nonneg.mpr (h (m+1) (Nat.succ_pos m)))
  · intro h k hk
    have hle := h _ (capacityKernel_isConcave hk)
    rw [capacity_efficiency X hk, capacity_efficiency Y hk] at hle
    linarith

/-- A.4. The two witnessing capacities reverse the strict comparison. -/
theorem crossing_spectra (X Y : CountableContactEnsemble) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : Y.rankTail i < X.rankTail i) (g : X.rankTail j < Y.rankTail j) :
    X.efficiencyPerContact (capacityKernel i) < Y.efficiencyPerContact (capacityKernel i) ∧
    Y.efficiencyPerContact (capacityKernel j) < X.efficiencyPerContact (capacityKernel j) := by
  rw [capacity_efficiency X hi, capacity_efficiency Y hi,
    capacity_efficiency X hj, capacity_efficiency Y hj]
  constructor <;> linarith

/-- A.5, including unbounded multiplicity support. The nonempty sets have
the same upper bounds, so their real suprema are equal. -/
theorem response_distance (X Y : CountableContactEnsemble) :
    sSup {t : ℝ | ∃ Ψ, IsConcaveResponse Ψ ∧ Ψ 1 = 1 ∧
      |X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ| = t} =
    sSup {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ |X.rankTail k - Y.rankTail k| = t} := by
  let A := {t : ℝ | ∃ Ψ, IsConcaveResponse Ψ ∧ Ψ 1 = 1 ∧
    |X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ| = t}
  let B := {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ |X.rankTail k - Y.rankTail k| = t}
  have hn : A.Nonempty :=
    ⟨_, capacityKernel 1, capacityKernel_isConcave le_rfl, capacityKernel_one le_rfl, rfl⟩
  have hm : B.Nonempty := ⟨_, 1, le_rfl, rfl⟩
  have hb : BddAbove B := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    have h := X.rankTail_nonneg k
    have i := Y.rankTail_nonneg k
    have j := X.rankTail_le_one k
    have l := Y.rankTail_le_one k
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu : upperBounds A = upperBounds B := by
    ext r
    have h := spectral_sensitivity_iff (fun k => X.rankTail k - Y.rankTail k)
      (fun Ψ => X.efficiencyPerContact Ψ - Y.efficiencyPerContact Ψ)
      (fun _ hc _ => response_difference X Y hc) r
    constructor
    · intro hr t ht
      obtain ⟨k, hk, rfl⟩ := ht
      exact h.mp (fun Ψ hc h1 => hr ⟨Ψ, hc, h1, rfl⟩) k hk
    · intro hr t ht
      obtain ⟨Ψ, hc, h1, rfl⟩ := ht
      exact h.mpr (fun k hk => hr ⟨k, hk, rfl⟩) Ψ hc h1
  have ha : BddAbove A := by
    change (upperBounds A).Nonempty
    rw [hu]
    exact hb
  have lhs := isLUB_csSup hn ha
  have rhs := isLUB_csSup hm hb
  unfold IsLUB at lhs
  rw [hu] at lhs
  exact lhs.unique rhs

end CountableContactEnsemble

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem response_sensitivity_iff (X : FiniteContactEnsemble ι)
    (Y : FiniteContactEnsemble κ) (r : ℝ) :
    (∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
      |X.responsePerContact Ψ - Y.responsePerContact Ψ| ≤ r) ↔
    (∀ k : ℕ, 1 ≤ k → |X.rankTail k - Y.rankTail k| ≤ r) :=
  spectral_sensitivity_iff (fun k => X.rankTail k - Y.rankTail k)
    (fun Ψ => X.responsePerContact Ψ - Y.responsePerContact Ψ)
    (fun Ψ h _ => multiplicity_spectrum_difference X Y Ψ h.1) r

/-- A cutoff is valid when it covers the data or the response is flat beyond it. -/
def FlatAfter (Ψ : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ n, M ≤ n → Ψ n = Ψ M

private theorem capacity_advantage_le
    (X : FiniteContactEnsemble ι) (Y : FiniteContactEnsemble κ)
    (M : ℕ) (hM : 1 ≤ M) (Ψ : ℕ → ℝ) (hc : IsConcaveResponse Ψ) (h1 : Ψ 1 = 1)
    (hcut : (X.maxCount ≤ M ∧ Y.maxCount ≤ M) ∨ FlatAfter Ψ M)
    (r : ℝ) (bound : ∀ k, 1 ≤ k → k ≤ M →
      X.responsePerContact (capacityKernel k) - Y.responsePerContact (capacityKernel k) ≤ r) :
    X.responsePerContact Ψ - Y.responsePerContact Ψ ≤ r := by
  have tail : ∀ m : ℕ, M ≤ m →
      secondDiff Ψ m * (X.rankTail (m+1) - Y.rankTail (m+1)) = 0 := by
    intro m hm
    rcases hcut with h | h
    · rw [X.rankTail_eq_zero_of_ge_maxCount (by omega),
          Y.rankTail_eq_zero_of_ge_maxCount (by omega), sub_self, mul_zero]
    · rw [secondDiff_eq, h (m+2) (by omega), h (m+1) (by omega), h m hm]
      ring
  rw [multiplicity_spectrum_difference _ _ _ hc.1,
      tsum_eq_sum (s := range M) (fun m hm => tail m (by simpa using hm))]
  calc
    _ ≤ ∑ m ∈ range M, |secondDiff Ψ m| * r := by
      refine sum_le_sum fun m hm => ?_
      have h := bound (m+1) (Nat.succ_pos _) (mem_range.mp hm)
      rw [capacity_clipping_efficiency _ (Nat.succ_pos _),
          capacity_clipping_efficiency _ (Nat.succ_pos _)] at h
      rw [abs_of_nonpos (hc.2.2.2 m)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (hc.2.2.2 m)
        (show 0 ≤ X.rankTail (m+1) - Y.rankTail (m+1) + r by linarith)]
    _ ≤ r := by
      rw [← sum_mul]
      rcases hcut with h | h
      · have hr := bound M hM le_rfl
        rw [capacity_clipping_efficiency _ hM, capacity_clipping_efficiency _ hM,
            X.rankTail_eq_zero_of_ge_maxCount h.1, Y.rankTail_eq_zero_of_ge_maxCount h.2] at hr
        obtain ⟨hs, ht⟩ := nonneg_concave_second_diff_summable Ψ hc.1 hc.2.2.1 hc.2.2.2
        have hsum := hs.sum_le_tsum (range M) (fun _ _ => abs_nonneg _)
        have hle := hsum.trans (ht.trans h1.le)
        exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ r by linarith)).trans (one_mul r).le
      · have he := fwdDiff_eq_sum_secondDiff Ψ hc.1 M
        rw [fwdDiff, h (M+1) (by omega), h1] at he
        simp_rw [abs_of_nonpos (hc.2.2.2 _)]
        rw [sum_neg_distrib, show -(∑ m ∈ range M, secondDiff Ψ m) = 1 by linarith, one_mul]

/-- H.1. The same capacity and competitor attain the worst-case upper bound
against every admissible shared response. Use the largest count as M, or take
the saturation cutoff when smaller. Competitors include the chosen schedule. -/
theorem capacity_regret_attained {A : Type*} [Fintype A]
    (E : A → FiniteContactEnsemble ι) (cost : A → ℝ) (a : A) (M : ℕ) (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ ∃ b : A,
      IsConcaveResponse (capacityKernel k) ∧ capacityKernel k 1 = 1 ∧
      FlatAfter (capacityKernel k) M ∧
      ∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
        ((∀ i, (E i).maxCount ≤ M) ∨ FlatAfter Ψ M) → ∀ i,
        ((E i).responsePerContact Ψ - cost i) - ((E a).responsePerContact Ψ - cost a) ≤
        ((E b).responsePerContact (capacityKernel k) - cost b) -
        ((E a).responsePerContact (capacityKernel k) - cost a) := by
  classical
  let score := fun p : ℕ × A =>
    ((E p.2).responsePerContact (capacityKernel p.1) - cost p.2) -
    ((E a).responsePerContact (capacityKernel p.1) - cost a)
  obtain ⟨⟨k,b⟩, hp, hb⟩ := exists_max_image ((Icc 1 M) ×ˢ (univ : Finset A)) score
    ⟨(1,a), by simp [hM]⟩
  obtain ⟨hk, hkM⟩ := mem_Icc.mp (mem_product.mp hp).1
  refine ⟨k, hk, hkM, b, capacityKernel_isConcave hk, capacityKernel_one hk, ?_, ?_⟩
  · intro n hn
    simp only [capacityKernel, min_eq_right (hkM.trans hn), min_eq_right hkM]
  · intro Ψ hc h1 cut i
    have valid : ((E i).maxCount ≤ M ∧ (E a).maxCount ≤ M) ∨ FlatAfter Ψ M :=
      cut.imp_left (fun h => ⟨h i, h a⟩)
    have hh := capacity_advantage_le (E i) (E a) M hM Ψ hc h1 valid
      (score (k,b) + cost i - cost a) (by
        intro l hl hlM
        have hu := hb (l,i) (by simp [hl, hlM])
        dsimp [score] at hu ⊢
        linarith)
    dsimp [score] at hh
    linarith

end Curvature
