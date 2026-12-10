import Mathlib

/-! # Effective degree
Chromatic and packet effective-degree definitions and elementary inequalities. -/

namespace Renewal

/-- Chromatic effective degree. -/
noncomputable def effectiveDegree (d χ : ℕ) : ℝ := (d : ℝ) / (χ : ℝ)

/-- Increasing the chromatic number cannot increase effective degree. -/
theorem effectiveDegree_antitone_chromatic
    (d χ₁ χ₂ : ℕ) (hχ₁ : 0 < χ₁) (hχ : χ₁ ≤ χ₂) :
    effectiveDegree d χ₂ ≤ effectiveDegree d χ₁ := by
  unfold effectiveDegree
  gcongr

/-- The effective degree is at most the nominal degree. -/
theorem effectiveDegree_le_degree
    (d χ : ℕ) (hχ : 1 ≤ χ) :
    effectiveDegree d χ ≤ d := by
  unfold effectiveDegree
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast (Nat.zero_lt_of_lt hχ)
  have hχR : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
  calc
    (d : ℝ) / (χ : ℝ) ≤ (d : ℝ) / 1 := by gcongr
    _ = d := by simp

/-- Packet effective degree used in the forward graphical memory theorem. -/
noncomputable def packetEffectiveDegree (d : ℕ) (packetSizes : Finset ℕ) : ℝ :=
  (d : ℝ)^2 / ∑ s ∈ packetSizes, (s : ℝ)^2

end Renewal
