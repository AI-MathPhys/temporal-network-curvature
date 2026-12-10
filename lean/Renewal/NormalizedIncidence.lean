import Mathlib.Algebra.Order.Chebyshev
import Renewal.Foundations

/-! # Normalized incidence eigenvalue

The largest generalized Rayleigh quotient of `(H Hᵀ, D)` is exactly the
uniform hyperedge size.  This is equivalent to the largest eigenvalue formula
for `D⁻¹´² H Hᵀ D⁻¹´²` when there are no isolated vertices.
-/

open scoped BigOperators
open Finset

namespace Renewal.NormalizedIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

def degree (H : Finset (Finset V)) (u : V) : ℕ :=
  (H.filter fun e => u ∈ e).card

def incidenceQuadratic (H : Finset (Finset V)) (z : V → ℝ) : ℝ :=
  ∑ e ∈ H, (∑ u ∈ e, z u) ^ 2

def degreeQuadratic (H : Finset (Finset V)) (z : V → ℝ) : ℝ :=
  ∑ u, (degree H u : ℝ) * (z u) ^ 2

/-- Largest generalized eigenvalue, defined by its Rayleigh quotient. -/
noncomputable def normalizedIncidenceLargestEigenvalue
    (H : Finset (Finset V)) : ℝ :=
  sSup {r : ℝ | ∃ z : V → ℝ, 0 < degreeQuadratic H z ∧
    r = incidenceQuadratic H z / degreeQuadratic H z}

theorem incidence_double_count (H : Finset (Finset V)) (f : V → ℝ) :
    (∑ e ∈ H, ∑ u ∈ e, f u) =
      ∑ u, (degree H u : ℝ) * f u := by
  classical
  calc
    (∑ e ∈ H, ∑ u ∈ e, f u) =
        ∑ e ∈ H, ∑ u, if u ∈ e then f u else 0 := by simp
    _ = ∑ u, ∑ e ∈ H, if u ∈ e then f u else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ u, (degree H u : ℝ) * f u := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        (∑ e ∈ H, if u ∈ e then f u else 0) =
            ∑ e ∈ H.filter (fun e => u ∈ e), f u := by
          rw [← Finset.sum_filter]
        _ = ((H.filter fun e => u ∈ e).card : ℝ) * f u := by simp
        _ = (degree H u : ℝ) * f u := by rfl

theorem incidenceQuadratic_le
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m) (z : V → ℝ) :
    incidenceQuadratic H z ≤ (m : ℝ) * degreeQuadratic H z := by
  unfold incidenceQuadratic degreeQuadratic
  calc
    (∑ e ∈ H, (∑ u ∈ e, z u) ^ 2) ≤
        ∑ e ∈ H, (e.card : ℝ) * ∑ u ∈ e, (z u) ^ 2 := by
      apply Finset.sum_le_sum
      intro e he
      exact sq_sum_le_card_mul_sum_sq
    _ = (m : ℝ) * (∑ e ∈ H, ∑ u ∈ e, (z u) ^ 2) := by
      calc
        (∑ e ∈ H, (e.card : ℝ) * ∑ u ∈ e, (z u) ^ 2) =
            ∑ e ∈ H, (m : ℝ) * ∑ u ∈ e, (z u) ^ 2 := by
          apply Finset.sum_congr rfl
          intro e he
          rw [huniform e he]
        _ = (m : ℝ) * (∑ e ∈ H, ∑ u ∈ e, (z u) ^ 2) := by
          rw [Finset.mul_sum]
    _ = (m : ℝ) * ∑ u, (degree H u : ℝ) * (z u) ^ 2 := by
      rw [incidence_double_count]

omit [Fintype V] [DecidableEq V] in theorem incidenceQuadratic_one
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m) :
    incidenceQuadratic H (fun _ => 1) = (H.card : ℝ) * (m : ℝ) ^ 2 := by
  unfold incidenceQuadratic
  simp_rw [show ∀ e : Finset V, (∑ _u ∈ e, (1 : ℝ)) = e.card by
    intro e
    simp]
  calc
    (∑ e ∈ H, ((e.card : ℝ)) ^ 2) =
        ∑ _e ∈ H, (m : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [huniform e he]
    _ = (H.card : ℝ) * (m : ℝ) ^ 2 := by simp

theorem degreeQuadratic_one
    (H : Finset (Finset V)) (m : ℕ)
    (huniform : ∀ e ∈ H, e.card = m) :
    degreeQuadratic H (fun _ => 1) = (H.card : ℝ) * (m : ℝ) := by
  unfold degreeQuadratic
  simp only [one_pow, mul_one]
  have hdc := incidence_double_count H (fun _ => (1 : ℝ))
  simp only [mul_one] at hdc
  rw [← hdc]
  simp_rw [show ∀ e : Finset V, (∑ _u ∈ e, (1 : ℝ)) = e.card by
    intro e
    simp]
  calc
    (∑ e ∈ H, (e.card : ℝ)) = ∑ _e ∈ H, (m : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [huniform e he]
    _ = (H.card : ℝ) * (m : ℝ) := by simp

/-- For a finite nonempty uniform hypergraph with no isolated vertices, the
largest normalized incidence eigenvalue is the edge size `m`. -/
theorem normalized_incidence_largest_eigenvalue
    (H : Finset (Finset V)) (m : ℕ)
    (hH : H.Nonempty) (hm : 0 < m)
    (huniform : ∀ e ∈ H, e.card = m)
    (_hNoIsolated : ∀ u, 0 < degree H u) :
    normalizedIncidenceLargestEigenvalue H = (m : ℝ) := by
  let ratios : Set ℝ := {r : ℝ | ∃ z : V → ℝ,
    0 < degreeQuadratic H z ∧
      r = incidenceQuadratic H z / degreeQuadratic H z}
  have hCard : 0 < (H.card : ℝ) := by exact_mod_cast hH.card_pos
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < degreeQuadratic H (fun _ => 1) := by
    rw [degreeQuadratic_one H m huniform]
    positivity
  have hm_mem : (m : ℝ) ∈ ratios := by
    refine ⟨fun _ => 1, hden, ?_⟩
    rw [incidenceQuadratic_one H m huniform,
      degreeQuadratic_one H m huniform]
    field_simp
  have hupper : ∀ r ∈ ratios, r ≤ (m : ℝ) := by
    rintro r ⟨z, hz, rfl⟩
    apply (div_le_iff₀ hz).2
    simpa [mul_comm] using incidenceQuadratic_le H m huniform z
  change sSup ratios = (m : ℝ)
  apply le_antisymm
  · exact csSup_le ⟨(m : ℝ), hm_mem⟩ hupper
  · exact le_csSup ⟨(m : ℝ), hupper⟩ hm_mem

end Renewal.NormalizedIncidence
