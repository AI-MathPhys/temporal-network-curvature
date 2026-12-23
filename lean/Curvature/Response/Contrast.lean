import Curvature.Response.Capacity

/-!
# Comparisons from a single spectral identity

Here d is the signed difference of the two tails. The arguments below
do not depend on how the ensemble is stored or on its multiplicity support.
-/

namespace Curvature
open Finset Filter

/-- Spectral representation of the advantage of one schedule over another. -/
def IsSpectralContrast (d : ℕ → ℝ) (adv : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ Ψ, IsConcaveResponse Ψ → adv Ψ = ∑' m : ℕ, secondDiff Ψ m * d (m + 1)

namespace IsSpectralContrast

variable {d : ℕ → ℝ} {adv : (ℕ → ℝ) → ℝ} (h : IsSpectralContrast d adv)
include h

theorem capacity {k : ℕ} (hk : 1 ≤ k) : adv (capacityKernel k) = -d k :=
  (h _ (capacityKernel_isConcave hk)).trans (capacity_series d hk)

theorem ordering :
    (∀ k, 1 ≤ k → 0 ≤ d k) ↔ (∀ Ψ, IsConcaveResponse Ψ → adv Ψ ≤ 0) := by
  constructor
  · intro hd Ψ hc
    rw [h Ψ hc]
    exact tsum_nonpos fun m =>
      mul_nonpos_of_nonpos_of_nonneg (hc.2.2.2 m) (hd (m+1) (Nat.succ_pos m))
  · intro hall k hk
    simpa only [h.capacity hk, neg_nonpos] using hall _ (capacityKernel_isConcave hk)

theorem crossing {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (pos : 0 < d i) (neg : d j < 0) :
    adv (capacityKernel i) < 0 ∧ 0 < adv (capacityKernel j) := by
  rw [h.capacity hi, h.capacity hj]
  exact ⟨neg_neg_of_pos pos, neg_pos.mpr neg⟩

end IsSpectralContrast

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
    rwa [capacity_series d hk, abs_neg] at hcap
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

/-- A vanishing absolute contrast has a maximum on the positive ranks.
The all-zero case is witnessed by rank one. -/
private theorem exists_peak {d : ℕ → ℝ} (hd : Tendsto d atTop (nhds 0)) :
    ∃ k, 1 ≤ k ∧ ∀ j, 1 ≤ j → |d j| ≤ |d k| := by
  by_cases pos : ∃ j, 1 ≤ j ∧ 0 < |d j|
  · obtain ⟨j,hj,hp⟩ := pos
    have tail := hd.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < |d j| by simpa using hp))
    obtain ⟨N,hN⟩ := eventually_atTop.1 tail
    have mem : j ∈ Icc 1 (max j N) := mem_Icc.mpr ⟨hj, le_max_left _ _⟩
    obtain ⟨k,hk,best⟩ := exists_max_image (Icc 1 (max j N)) (fun k => |d k|) ⟨j,mem⟩
    refine ⟨k,(mem_Icc.mp hk).1,fun i hi => ?_⟩
    by_cases small : i ≤ max j N
    · exact best i (mem_Icc.mpr ⟨hi,small⟩)
    · exact (hN i (by omega)).le.trans (best j mem)
  · push Not at pos
    exact ⟨1,le_rfl,fun j hj => (pos j hj).trans (abs_nonneg _)⟩

/-- A single capacity attains both suprema in A.5. -/
theorem IsSpectralContrast.attained {d : ℕ → ℝ} {adv : (ℕ → ℝ) → ℝ}
    (h : IsSpectralContrast d adv) (hd : Tendsto d atTop (nhds 0)) :
    ∃ k, 1 ≤ k ∧ |adv (capacityKernel k)| = |d k| ∧
      IsGreatest {t : ℝ | ∃ Ψ, IsConcaveResponse Ψ ∧ Ψ 1 = 1 ∧ |adv Ψ| = t} |d k| ∧
      IsGreatest {t : ℝ | ∃ j, 1 ≤ j ∧ |d j| = t} |d k| := by
  obtain ⟨k,hk,best⟩ := exists_peak hd
  have eq : |adv (capacityKernel k)| = |d k| := by rw [h.capacity hk, abs_neg]
  have bound := (spectral_sensitivity_iff d adv (fun Ψ hc _ => h Ψ hc) _).mpr best
  refine ⟨k,hk,eq,⟨⟨_,capacityKernel_isConcave hk,capacityKernel_one hk,eq⟩,?_⟩,
    ⟨⟨k,hk,rfl⟩,?_⟩⟩
  · rintro _ ⟨Ψ,hc,h1,rfl⟩
    exact bound Ψ hc h1
  · rintro _ ⟨j,hj,rfl⟩
    exact best j hj

theorem IsSpectralContrast.agreement {d : ℕ → ℝ} {adv : (ℕ → ℝ) → ℝ}
    (h : IsSpectralContrast d adv) :
    (∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 → adv Ψ = 0) ↔ (∀ k, 1 ≤ k → d k = 0) := by
  simpa only [abs_nonpos_iff] using spectral_sensitivity_iff d adv (fun Ψ hc _ => h Ψ hc) 0

end Curvature
