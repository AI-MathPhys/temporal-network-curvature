import Curvature.Reach.Paths

/-! # Source-inclusive reach and the error from truncating paths at two hops -/

namespace Curvature.TemporalGraph
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

/-- Expected number reached in at most two steps, including the source. -/
noncomputable def twoHopMean (i : V) (D : ℝ) (p : Fin m → ℝ) : ℝ :=
  1 + ∑ j ∈ univ.erase i, G.PLe2 p i j D

/-- Expected number reached by any strictly time-ordered walk. -/
noncomputable def meanReach (i : V) (D : ℝ) (p : Fin m → ℝ) : ℝ :=
  1 + ∑ j ∈ univ.erase i, G.fullReachProb p i j D

/-- Sum of the target-wise bounds on the reach missed by two hops. -/
noncomputable def remainder (i : V) (D : ℝ) (p : Fin m → ℝ) : ℝ :=
  let S := G.toCertifiedStepSpec i D
  let B := (G.distinctTimesLe D).length
  ∑ j ∈ univ.erase i,
    (min 1 (min (G.PLe2 p i j D + S.fBar p B j) (S.aBar p B j)) - G.PLe2 p i j D)

/-- The Boole upper estimate H. -/
noncomputable def upperReach (i : V) (D : ℝ) (p : Fin m → ℝ) : ℝ :=
  G.twoHopMean i D p + G.remainder i D p

theorem twoHopMean_pos (i : V) (D : ℝ) {p : Fin m → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 < G.twoHopMean i D p :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => bernProb_nonneg hp hp' _)

/-- **Unconditional Raw-Graph Theorem (`thm:certified`, equation `eq:certified_sandwich`)**:
For EVERY finite pairwise temporal graph `G : TemporalGraph V m` (possibly cyclic, with
arbitrary simultaneous contact batches), source `i : V`, deadline `D : ℝ`, and rates `0 ≤ p e ≤ 1`,
the exact two-hop reach `N_2` (Theorem `thm:twohop`), exact full SI expected reach `E[N_SI]`
over all strictly time-ordered causal walks of arbitrary length, and Boole–monotone
remainder `U` computed by `G.toCertifiedStepSpec i D` satisfy unconditionally:
`N_2 ≤ E[N_SI] ≤ N_2 + U` and `0 ≤ U`. -/
theorem certified_multihop_sandwich_exact
    (i : V) (D : ℝ) {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G.twoHopMean i D p ≤ G.meanReach i D p ∧
    G.meanReach i D p ≤ G.upperReach i D p ∧ 0 ≤ G.remainder i D p := by
  set S := G.toCertifiedStepSpec i D
  set B := (G.distinctTimesLe D).length
  have hsub : ∀ ℓ ≠ i, ∀ ω, G.reachLe2Event i ℓ D ω → G.fullReachEvent i ℓ D ω := by
    intro ℓ hli ω h2
    rw [G.fullReachEvent_iff_stageReach]
    rcases (G.reachLe2Event_iff_simple12 hli D ω).mp h2 with ⟨t, vs, hp⟩ | ⟨t, vs, hp⟩
    · exact Or.inr ⟨1, t, vs, hp⟩
    · exact Or.inr ⟨2, t, vs, hp⟩
  have hcover : ∀ ℓ ≠ i, ∀ ω,
      G.fullReachEvent i ℓ D ω → G.reachLe2Event i ℓ D ω ∨ S.longPathEvent B ℓ ω := by
    intro ℓ hli ω hfull
    rw [G.fullReachEvent_iff_stageReach] at hfull
    rcases hfull with rfl | ⟨k, t, vs, hp⟩
    · exact absurd rfl hli
    · have hk1 := hp.len_pos
      by_cases h1 : k = 1
      · subst h1
        exact Or.inl ((G.reachLe2Event_iff_simple12 hli D ω).mpr (Or.inl ⟨t, vs, hp⟩))
      · by_cases h2 : k = 2
        · subst h2
          exact Or.inl ((G.reachLe2Event_iff_simple12 hli D ω).mpr (Or.inr ⟨t, vs, hp⟩))
        · exact Or.inr ⟨k, by omega, t, vs, hp⟩
  have h_aBar : ∀ ℓ ≠ i, bernProb p (G.fullReachEvent i ℓ D) ≤ S.aBar p B ℓ := by
    intro ℓ _
    rw [bernProb_congr p (G.fullReachEvent_iff_stageReach i ℓ D)]
    exact S.prob_reach_le_aBar hp0 hp1 B ℓ
  have h_fBar : ∀ ℓ ≠ i, bernProb p (S.longPathEvent B ℓ) ≤ S.fBar p B ℓ :=
    fun _ hli => S.prob_long_le_fBar hp0 hp1 B hli
  exact certified_multihop_sandwich (i := i) hp0 hp1
    (G.reachLe2Event i · D) (G.fullReachEvent i · D) (S.longPathEvent B)
    (S.aBar p B) (S.fBar p B) hsub hcover h_aBar h_fBar

/-- Constant-probability case of the same bound, as in C.4. -/
theorem constant_rate_sandwich (i : V) (D : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    G.twoHopMean i D (fun _ => r) ≤ G.meanReach i D (fun _ => r) ∧
    G.meanReach i D (fun _ => r) ≤ G.upperReach i D (fun _ => r) ∧
    0 ≤ G.remainder i D (fun _ => r) :=
  G.certified_multihop_sandwich_exact i D (fun _ => hr) (fun _ => hr')

/-- The two schedules may have different contact sets, vertices, deadlines and rates. -/
theorem certified_spreading_reversal_exact
    {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ}
    (i : V) (D : ℝ) (F : TemporalGraph W n) (j : W) (T : ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (gap : G.upperReach i D p < F.twoHopMean j T q) :
    G.meanReach i D p < F.meanReach j T q :=
  certified_spreading_reversal (G.certified_multihop_sandwich_exact i D hp hp').2.1
    (F.certified_multihop_sandwich_exact j T hq hq').1 gap

end Curvature.TemporalGraph
