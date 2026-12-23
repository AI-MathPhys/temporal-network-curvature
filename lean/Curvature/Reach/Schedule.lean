import Mathlib

/-! # Finite temporal schedules with shared or one-way contacts -/

namespace Curvature

/-- A finite pairwise temporal graph with `m` timestamped contacts. -/
structure TemporalGraph (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) where
  time : Fin m → ℝ
  u : Fin m → V
  v : Fin m → V
  loopless : ∀ e, u e ≠ v e
  /-- Every contact permits u → v. Undirected contacts also permit v → u. -/
  bidirectional : Fin m → Bool := fun _ => true

namespace TemporalGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

/-- Unordered endpoint pair `{u_e, v_e}` of contact `e`. -/
def edgePair (e : Fin m) : Finset V :=
  {G.u e, G.v e}

/-- Each permitted direction refers to the same opening indicator for this contact. -/
def allows (e : Fin m) (x y : V) : Prop :=
  G.edgePair e = {x, y} ∧ (G.u e = x ∨ G.bidirectional e = true)

/-- Contacts permitting transmission from x to y by the deadline. -/
noncomputable def contactsOn (x y : V) (D : ℝ) : Finset (Fin m) :=
  letI := Classical.decPred (fun e : Fin m => G.time e ≤ D ∧ G.allows e x y)
  Finset.univ.filter (fun e => G.time e ≤ D ∧ G.allows e x y)

lemma mem_contactsOn {x y : V} {D : ℝ} {e : Fin m} :
    e ∈ G.contactsOn x y D ↔ G.time e ≤ D ∧ G.allows e x y := by
  unfold contactsOn
  simp

/-- Unordered endpoint characterization using `G.loopless`. -/
lemma edgePair_eq_pair_iff (e : Fin m) {x y : V} :
    G.edgePair e = {x, y} ↔ (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x) := by
  constructor
  · intro h
    have hu : G.u e ∈ ({x, y} : Finset V) := by rw [← h]; simp [edgePair]
    have hv : G.v e ∈ ({x, y} : Finset V) := by rw [← h]; simp [edgePair]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exfalso; exact G.loopless e (hu.trans hv.symm)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exfalso; exact G.loopless e (hu.trans hv.symm)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp [edgePair, h1, h2]
    · simp [edgePair, h1, h2, Finset.pair_comm]

lemma ne_of_edgePair_eq {e : Fin m} {x y : V} (h : G.edgePair e = {x, y}) : x ≠ y := by
  intro hxy
  subst hxy
  rcases (G.edgePair_eq_pair_iff e).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact G.loopless e (h1.trans h2.symm)
  · exact G.loopless e (h1.trans h2.symm)

end TemporalGraph
end Curvature
