import Curvature.Reach.TwoHop
import Curvature.Reach.Propagation

/-!
# From timestamped contacts to path events

Walk reduction, strict batch times and the construction of a propagation
specification are independent of the numerical contact probabilities.
-/
namespace Curvature.TemporalGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

/-- A strictly time-ordered open causal walk in edge subset `S` starting at `i`, ending at `ℓ`,
of length `k ≥ 1`, with last contact timestamp `t_last`. -/
inductive OpenWalkIn (S : Finset (Fin m)) (ω : Fin m → Bool) (i : V) : V → ℕ → ℝ → Prop
  | single {e : Fin m} {ℓ : V} (he : e ∈ S) (hopen : ω e = true)
      (hend : G.allows e i ℓ) :
      OpenWalkIn S ω i ℓ 1 (G.time e)
  | step {j ℓ : V} {k : ℕ} {t_prev : ℝ} {e : Fin m}
      (hprev : OpenWalkIn S ω i j k t_prev)
      (he : e ∈ S) (hopen : ω e = true)
      (hend : G.allows e j ℓ)
      (htime : t_prev < G.time e) :
      OpenWalkIn S ω i ℓ (k + 1) (G.time e)

/-- A strictly time-ordered open *simple* causal path in edge subset `S` with vertex sequence `vs`,
starting at `i`, ending at `ℓ`, of length `k ≥ 1`, with last contact timestamp `t_last`. -/
inductive SimplePathIn (S : Finset (Fin m)) (ω : Fin m → Bool) (i : V) :
    V → ℕ → ℝ → List V → Prop
  | single {e : Fin m} {ℓ : V} (he : e ∈ S) (hopen : ω e = true)
      (hne : i ≠ ℓ) (hend : G.allows e i ℓ) :
      SimplePathIn S ω i ℓ 1 (G.time e) [i, ℓ]
  | step {j ℓ : V} {k : ℕ} {t_prev : ℝ} {vs : List V} {e : Fin m}
      (hprev : SimplePathIn S ω i j k t_prev vs)
      (he : e ∈ S) (hopen : ω e = true)
      (hend : G.allows e j ℓ)
      (htime : t_prev < G.time e)
      (hfresh : ℓ ∉ vs) :
      SimplePathIn S ω i ℓ (k + 1) (G.time e) (vs ++ [ℓ])

section PathLemmas

variable {G : TemporalGraph V m}

lemma SimplePathIn.i_mem {S : Finset (Fin m)} {ω : Fin m → Bool} {i ℓ : V}
    {k : ℕ} {t : ℝ} {vs : List V} (h : G.SimplePathIn S ω i ℓ k t vs) : i ∈ vs := by
  induction h with
  | single => simp
  | step _ _ _ _ _ _ ih => exact List.mem_append_left _ ih

lemma SimplePathIn.ne_start {S : Finset (Fin m)} {ω : Fin m → Bool} {i ℓ : V}
    {k : ℕ} {t : ℝ} {vs : List V} (h : G.SimplePathIn S ω i ℓ k t vs) : ℓ ≠ i := by
  cases h with
  | single _ _ hne _ => exact hne.symm
  | step hprev _ _ _ _ hfresh =>
    intro hEq
    subst hEq
    exact hfresh hprev.i_mem

lemma SimplePathIn.len_pos {S : Finset (Fin m)} {ω : Fin m → Bool} {i ℓ : V}
    {k : ℕ} {t : ℝ} {vs : List V} (h : G.SimplePathIn S ω i ℓ k t vs) : 1 ≤ k := by
  cases h <;> omega

lemma SimplePathIn.mono {S₁ S₂ : Finset (Fin m)} (hsub : S₁ ⊆ S₂) {ω : Fin m → Bool}
    {i ℓ : V} {k : ℕ} {t : ℝ} {vs : List V}
    (h : G.SimplePathIn S₁ ω i ℓ k t vs) : G.SimplePathIn S₂ ω i ℓ k t vs := by
  induction h with
  | single he hopen hne hend => exact .single (hsub he) hopen hne hend
  | step _ he hopen hend htime hfresh ih => exact .step ih (hsub he) hopen hend htime hfresh

lemma SimplePathIn.congr_cfg {S : Finset (Fin m)} {ω₁ ω₂ : Fin m → Bool}
    (hcfg : ∀ e ∈ S, ω₁ e = ω₂ e) {i ℓ : V} {k : ℕ} {t : ℝ} {vs : List V}
    (h : G.SimplePathIn S ω₁ i ℓ k t vs) : G.SimplePathIn S ω₂ i ℓ k t vs := by
  induction h with
  | single he hopen hne hend =>
    exact .single he (by rw [← hcfg _ he]; exact hopen) hne hend
  | step _ he hopen hend htime hfresh ih =>
    exact .step ih he (by rw [← hcfg _ he]; exact hopen) hend htime hfresh

/-- Every edge used by a `SimplePathIn S` has timestamp `≤ t_last`, so the path lives inside
`S.filter (fun e => G.time e ≤ t_last)`. -/
lemma SimplePathIn.restrict_le {S : Finset (Fin m)} {ω : Fin m → Bool}
    {i ℓ : V} {k : ℕ} {t : ℝ} {vs : List V}
    (h : G.SimplePathIn S ω i ℓ k t vs) :
    letI := Classical.decPred (fun e : Fin m => G.time e ≤ t)
    G.SimplePathIn (S.filter (fun e => G.time e ≤ t)) ω i ℓ k t vs := by
  classical
  induction h with
  | @single e ℓ he hopen hne hend =>
    exact .single (Finset.mem_filter.mpr ⟨he, le_rfl⟩) hopen hne hend
  | @step j ℓ k t_prev vs e hprev he hopen hend htime hfresh ih =>
    have hsub : S.filter (fun e' => G.time e' ≤ t_prev) ⊆ S.filter (fun e' => G.time e' ≤ G.time e) := by
      intro e' he'
      rw [Finset.mem_filter] at he' ⊢
      exact ⟨he'.1, le_trans he'.2 (le_of_lt htime)⟩
    exact .step (ih.mono hsub) (Finset.mem_filter.mpr ⟨he, le_rfl⟩) hopen hend htime hfresh

/-- Every simple path is in particular an open causal walk. -/
lemma SimplePathIn.toOpenWalkIn {S : Finset (Fin m)} {ω : Fin m → Bool}
    {i ℓ : V} {k : ℕ} {t : ℝ} {vs : List V}
    (h : G.SimplePathIn S ω i ℓ k t vs) : G.OpenWalkIn S ω i ℓ k t := by
  induction h with
  | single he hopen _ hend => exact .single he hopen hend
  | step _ he hopen hend htime _ ih => exact .step ih he hopen hend htime

/-- Prefix extraction along a simple path: any visited vertex `x ∈ vs` with `x ≠ i` is
already reached by a simple prefix at timestamp `t' ≤ t`. -/
lemma SimplePathIn.prefix_of_mem {S : Finset (Fin m)} {ω : Fin m → Bool}
    {i ℓ : V} {k : ℕ} {t : ℝ} {vs : List V}
    (h : G.SimplePathIn S ω i ℓ k t vs) {x : V} (hx : x ∈ vs) (hxi : x ≠ i) :
    ∃ k' t' vs', t' ≤ t ∧ G.SimplePathIn S ω i x k' t' vs' := by
  induction h with
  | @single e ℓ he hopen hne hend =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxi
    · exact ⟨1, G.time e, [i, x], le_rfl, .single he hopen hne hend⟩
  | @step j ℓ k t_prev vs e hprev he hopen hend htime hfresh ih =>
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx_prev | rfl
    · rcases ih hx_prev with ⟨k', t', vs', ht', hp'⟩
      exact ⟨k', t', vs', le_trans ht' (le_of_lt htime), hp'⟩
    · exact ⟨k + 1, G.time e, vs ++ [x], le_rfl, .step hprev he hopen hend htime hfresh⟩

/-- **Cycle-shortcut theorem**: every strictly time-ordered open causal walk from `i` to `ℓ ≠ i`
can be shortcut to a strictly time-ordered *simple* causal path arriving no later (`t' ≤ t`). -/
theorem OpenWalkIn.exists_simplePath {S : Finset (Fin m)} {ω : Fin m → Bool}
    {i ℓ : V} {k : ℕ} {t : ℝ}
    (h : G.OpenWalkIn S ω i ℓ k t) (hli : ℓ ≠ i) :
    ∃ k' t' vs', t' ≤ t ∧ G.SimplePathIn S ω i ℓ k' t' vs' := by
  induction h with
  | @single e ℓ he hopen hend =>
    exact ⟨1, G.time e, [i, ℓ], le_rfl, .single he hopen hli.symm hend⟩
  | @step j ℓ k t_prev e hprev he hopen hend htime ih =>
    by_cases hji : j = i
    · rw [hji] at hend
      exact ⟨1, G.time e, [i, ℓ], le_rfl, .single he hopen hli.symm hend⟩
    · rcases ih hji with ⟨k', t', vs', ht', hsp⟩
      by_cases hmem : ℓ ∈ vs'
      · rcases hsp.prefix_of_mem hmem hli with ⟨k'', t'', vs'', ht'', hsp''⟩
        exact ⟨k'', t'', vs'', le_trans ht'' (le_trans ht' (le_of_lt htime)), hsp''⟩
      · exact ⟨k' + 1, G.time e, vs' ++ [ℓ], le_rfl,
          .step hsp he hopen hend (lt_of_le_of_lt ht' htime) hmem⟩

end PathLemmas

/-! #### Chronological Timestamp Batches on `TemporalGraph` -/

/-- Sorted list of distinct contact timestamps `≤ D`. -/
noncomputable def distinctTimesLe (D : ℝ) : List ℝ :=
  letI := Classical.decPred (fun e : Fin m => G.time e ≤ D)
  ((Finset.univ.filter (fun e => G.time e ≤ D)).image G.time).sort (· ≤ ·)

lemma mem_distinctTimesLe {D τ : ℝ} :
    τ ∈ G.distinctTimesLe D ↔ ∃ e : Fin m, G.time e ≤ D ∧ G.time e = τ := by
  classical
  unfold distinctTimesLe
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (Finset.mem_filter.mp he).2, rfl⟩
  · rintro ⟨e, hle, rfl⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hle⟩, rfl⟩

lemma pairwise_lt_distinctTimesLe (D : ℝ) :
    (G.distinctTimesLe D).Pairwise (· < ·) := by
  classical
  unfold distinctTimesLe
  have hle := Finset.pairwise_sort
    ((Finset.univ.filter (fun e => G.time e ≤ D)).image G.time) (· ≤ ·)
  have hnd := Finset.sort_nodup
    ((Finset.univ.filter (fun e => G.time e ≤ D)).image G.time) (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

lemma distinctTimesLe_strictMono (D : ℝ) {a b : ℕ}
    (ha : a < (G.distinctTimesLe D).length) (hb : b < (G.distinctTimesLe D).length)
    (hab : a < b) :
    (G.distinctTimesLe D)[a] < (G.distinctTimesLe D)[b] :=
  List.pairwise_iff_getElem.mp (G.pairwise_lt_distinctTimesLe D) a b ha hb hab

/-- Contacts strictly before timestamp batch `t` (and `≤ D`). -/
noncomputable def stageEdges (D : ℝ) (t : ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun e =>
    G.time e ≤ D ∧ if h : t < (G.distinctTimesLe D).length
      then G.time e < (G.distinctTimesLe D)[t] else True)

lemma mem_stageEdges {D : ℝ} {t : ℕ} {e : Fin m} :
    e ∈ G.stageEdges D t ↔
      G.time e ≤ D ∧ if h : t < (G.distinctTimesLe D).length
        then G.time e < (G.distinctTimesLe D)[t] else True := by
  classical
  unfold stageEdges
  simp

lemma stageEdges_zero (D : ℝ) : G.stageEdges D 0 = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false, mem_stageEdges]
  rintro ⟨hle, hlt⟩
  have hmem : G.time e ∈ G.distinctTimesLe D := G.mem_distinctTimesLe.mpr ⟨e, hle, rfl⟩
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have h0 : 0 < (G.distinctTimesLe D).length := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  simp only [h0, dite_true] at hlt
  by_cases hk0 : k = 0
  · subst hk0; rw [hget] at hlt; exact lt_irrefl _ hlt
  · have hlt0 := G.distinctTimesLe_strictMono D h0 hk (Nat.pos_of_ne_zero hk0)
    linarith [hget]

lemma stageEdges_all (D : ℝ) {t : ℕ} (ht : (G.distinctTimesLe D).length ≤ t) {e : Fin m} :
    e ∈ G.stageEdges D t ↔ G.time e ≤ D := by
  rw [mem_stageEdges]
  have hnot : ¬ t < (G.distinctTimesLe D).length := Nat.not_lt.mpr ht
  simp [hnot]

/-- Exact one-batch decomposition of `stageEdges D (t + 1)`. -/
lemma mem_stageEdges_succ {D : ℝ} {t : ℕ} {e : Fin m} :
    e ∈ G.stageEdges D (t + 1) ↔
      e ∈ G.stageEdges D t ∨
        ∃ h : t < (G.distinctTimesLe D).length, G.time e = (G.distinctTimesLe D)[t] := by
  constructor
  · intro he
    rw [mem_stageEdges] at he
    rcases he with ⟨hle, hcond⟩
    by_cases ht : t < (G.distinctTimesLe D).length
    · have hmem : G.time e ∈ G.distinctTimesLe D := G.mem_distinctTimesLe.mpr ⟨e, hle, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have hkle : k ≤ t := by
        by_cases ht1 : t + 1 < (G.distinctTimesLe D).length
        · simp only [ht1, dite_true] at hcond
          by_contra hgt
          have hlt_k : t + 1 ≤ k := Nat.not_le.mp hgt
          rcases lt_or_eq_of_le hlt_k with hlt' | rfl
          · have := G.distinctTimesLe_strictMono D ht1 hk hlt'
            linarith [hget]
          · linarith [hget]
        · omega
      rcases lt_or_eq_of_le hkle with hlt_k | rfl
      · left
        rw [mem_stageEdges]
        refine ⟨hle, ?_⟩
        simp only [ht, dite_true]
        rw [← hget]
        exact G.distinctTimesLe_strictMono D hk ht hlt_k
      · right
        exact ⟨ht, hget.symm⟩
    · left
      rw [mem_stageEdges]
      exact ⟨hle, by simp [ht]⟩
  · rintro (he | ⟨ht, heq⟩)
    · rw [mem_stageEdges] at he ⊢
      refine ⟨he.1, ?_⟩
      split_ifs with ht1
      have ht : t < (G.distinctTimesLe D).length := Nat.lt_of_succ_lt ht1
      simp only [ht, dite_true] at he
      exact lt_trans he.2 (G.distinctTimesLe_strictMono D ht ht1 (Nat.lt_succ_self t))
    · rw [mem_stageEdges]
      have hmem : (G.distinctTimesLe D)[t] ∈ G.distinctTimesLe D := List.getElem_mem ht
      obtain ⟨e', hle', heq'⟩ := G.mem_distinctTimesLe.mp hmem
      refine ⟨by linarith [heq, heq'], ?_⟩
      split_ifs with ht1
      rw [heq]
      exact G.distinctTimesLe_strictMono D ht ht1 (Nat.lt_succ_self t)

/-- If `e ∈ stageEdges D (t + 1)` and `G.time e' < G.time e`, then `e' ∈ stageEdges D t`. -/
lemma mem_stageEdges_of_lt_succ {D : ℝ} {t : ℕ} {e e' : Fin m}
    (he : e ∈ G.stageEdges D (t + 1)) (hlt : G.time e' < G.time e) :
    e' ∈ G.stageEdges D t := by
  have hle_e : G.time e ≤ D := (G.mem_stageEdges.mp he).1
  have hle_e' : G.time e' ≤ D := le_trans (le_of_lt hlt) hle_e
  rw [G.mem_stageEdges_succ] at he
  rcases he with he_prev | ⟨ht, heq⟩
  · rw [G.mem_stageEdges] at he_prev ⊢
    refine ⟨hle_e', ?_⟩
    split_ifs with ht
    simp only [ht, dite_true] at he_prev
    exact lt_trans hlt he_prev.2
  · rw [G.mem_stageEdges]
    refine ⟨hle_e', ?_⟩
    simp only [ht, dite_true]
    linarith [heq]

/-- Candidate orientations of contacts in timestamp batch `t`. -/
noncomputable def candidateBatch (D : ℝ) (t : ℕ) : List (Fin m × V × V) := by
  classical
  exact if h : t < (G.distinctTimesLe D).length then
    (Finset.univ.filter (fun e : Fin m => G.time e = (G.distinctTimesLe D)[t])).toList.flatMap
      (fun e => [(e, G.u e, G.v e), (e, G.v e, G.u e)])
  else []

lemma mem_candidateBatch {D : ℝ} {t : ℕ} {c : Fin m × V × V} :
    c ∈ G.candidateBatch D t ↔
      ∃ h : t < (G.distinctTimesLe D).length,
        G.time c.1 = (G.distinctTimesLe D)[t] ∧ G.edgePair c.1 = {c.2.1, c.2.2} := by
  classical
  unfold candidateBatch
  split_ifs with ht
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hmem⟩
      rw [Finset.mem_toList, Finset.mem_filter] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨ht, he.2, (G.edgePair_eq_pair_iff e).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨ht, he.2, (G.edgePair_eq_pair_iff e).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨_, htime, hpair⟩
      rcases c with ⟨e, a, b⟩
      refine ⟨e, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htime⟩), ?_⟩
      rcases (G.edgePair_eq_pair_iff e).mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2]
  · simp [ht]

/-- Keep only allowed directions. A shared contact appears at most once per target. -/
noncomputable def stageBatch (D : ℝ) (t : ℕ) : List (Fin m × V × V) :=
  (G.candidateBatch D t).filter fun c => G.u c.1 = c.2.1 ∨ G.bidirectional c.1 = true

lemma mem_stageBatch {D : ℝ} {t : ℕ} {c : Fin m × V × V} :
    c ∈ G.stageBatch D t ↔
      ∃ h : t < (G.distinctTimesLe D).length,
        G.time c.1 = (G.distinctTimesLe D)[t] ∧ G.allows c.1 c.2.1 c.2.2 := by
  simp only [stageBatch, List.mem_filter, mem_candidateBatch, decide_eq_true_eq, allows]
  constructor
  · rintro ⟨⟨h, ht, hp⟩, hd⟩
    exact ⟨h, ht, hp, hd⟩
  · rintro ⟨h, ht, hp, hd⟩
    exact ⟨⟨h, ht, hp⟩, hd⟩

private lemma nodup_flatMap_dir_filter (L : List (Fin m)) (hnd : L.Nodup) (ℓ : V) :
    (((L.flatMap (fun e => [(e, G.u e, G.v e), (e, G.v e, G.u e)])).filter
      (fun c => c.2.2 = ℓ)).map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at hnd
    have htail_mem : ∀ x ∈ (((es.flatMap (fun e' => [(e', G.u e', G.v e'), (e', G.v e', G.u e')])).filter
        (fun c => c.2.2 = ℓ)).map Prod.fst), x ∈ es := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      have hc' := (List.mem_filter.mp hc).1
      rcases List.mem_flatMap.mp hc' with ⟨e', he', hpair⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl <;> exact he'
    simp only [List.flatMap_cons, List.filter_append, List.map_append]
    have hhead : ([(e, G.u e, G.v e), (e, G.v e, G.u e)].filter (fun c => c.2.2 = ℓ)).map Prod.fst =
        if G.v e = ℓ ∨ G.u e = ℓ then [e] else [] := by
      have hne : G.u e ≠ G.v e := G.loopless e
      by_cases hv : G.v e = ℓ <;> by_cases hu : G.u e = ℓ
      · exfalso; exact hne (hu.trans hv.symm)
      · simp [hv, hu]
      · simp [hv, hu]
      · simp [hv, hu]
    rw [hhead]
    split_ifs
    · rw [List.singleton_append, List.nodup_cons]
      exact ⟨fun he_in => hnd.1 (htail_mem e he_in), ih hnd.2⟩
    · simpa using ih hnd.2

private lemma foldl_or_iff {α : Type*} (L : List α) (P : α → (Fin m → Bool) → Prop)
    (init : (Fin m → Bool) → Prop) (ω : Fin m → Bool) :
    (L.foldl (fun acc c => fun ω' => acc ω' ∨ P c ω') init) ω ↔
      init ω ∨ ∃ c ∈ L, P c ω := by
  induction L generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- **Exact canonical `CertifiedStepSpec` constructed directly from raw `TemporalGraph` paths**
with ZERO external assumptions. -/
noncomputable def toCertifiedStepSpec (i : V) (D : ℝ) : CertifiedStepSpec V m i where
  reachEvent t ℓ ω :=
    ℓ = i ∨ ∃ k t_last vs, G.SimplePathIn (G.stageEdges D t) ω i ℓ k t_last vs
  exactTwoHopEvent t ℓ ω :=
    ∃ t_last vs, G.SimplePathIn (G.stageEdges D t) ω i ℓ 2 t_last vs
  longPathEvent t ℓ ω :=
    ∃ k ≥ 3, ∃ t_last vs, G.SimplePathIn (G.stageEdges D t) ω i ℓ k t_last vs
  preSupport t := G.stageEdges D t
  batchAt t := G.stageBatch D t
  init_reach_source _ := Or.inl rfl
  init_reach_other ℓ hne ω := by
    rintro (rfl | ⟨k, t_last, vs, hp⟩)
    · exact hne rfl
    · rw [G.stageEdges_zero] at hp
      cases hp with
      | single he => exact (Finset.notMem_empty _ he).elim
      | step _ he => exact (Finset.notMem_empty _ he).elim
  init_long ℓ ω := by
    rintro ⟨k, _, t_last, vs, hp⟩
    rw [G.stageEdges_zero] at hp
    cases hp with
    | single he => exact (Finset.notMem_empty _ he).elim
    | step _ he => exact (Finset.notMem_empty _ he).elim
  reach_dep t ℓ ω₁ ω₂ hcfg := by
    constructor
    · rintro (rfl | ⟨k, t_last, vs, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, t_last, vs, hp.congr_cfg hcfg⟩
    · rintro (rfl | ⟨k, t_last, vs, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, t_last, vs, hp.congr_cfg fun e he => (hcfg e he).symm⟩
  twohop_dep t ℓ ω₁ ω₂ hcfg := by
    constructor
    · rintro ⟨t_last, vs, hp⟩; exact ⟨t_last, vs, hp.congr_cfg hcfg⟩
    · rintro ⟨t_last, vs, hp⟩; exact ⟨t_last, vs, hp.congr_cfg fun e he => (hcfg e he).symm⟩
  long_dep t ℓ ω₁ ω₂ hcfg := by
    constructor
    · rintro ⟨k, hk, t_last, vs, hp⟩; exact ⟨k, hk, t_last, vs, hp.congr_cfg hcfg⟩
    · rintro ⟨k, hk, t_last, vs, hp⟩
      exact ⟨k, hk, t_last, vs, hp.congr_cfg fun e he => (hcfg e he).symm⟩
  batch_nodup_target t ℓ := by
    classical
    have sub : List.Sublist (G.stageBatch D t) (G.candidateBatch D t) := List.filter_sublist
    refine List.Nodup.sublist ((sub.filter (fun c => decide (c.2.2 = ℓ))).map Prod.fst) ?_
    unfold candidateBatch
    split_ifs with ht
    · exact G.nodup_flatMap_dir_filter _ (Finset.nodup_toList _) ℓ
    · simp
  batch_disj_pre t c hc he_in := by
    obtain ⟨ht, htime, _⟩ := G.mem_stageBatch.mp hc
    have hlt := (G.mem_stageEdges.mp he_in).2
    simp only [ht, dite_true] at hlt
    linarith [htime]
  reach_step_sub t ℓ ω hreach := by
    rw [foldl_or_iff]
    rcases hreach with rfl | ⟨k, t_last, vs, hp⟩
    · exact Or.inl (Or.inl rfl)
    · cases hp with
      | @single e ℓ he hopen hne hend =>
        rw [G.mem_stageEdges_succ] at he
        rcases he with he_prev | ⟨ht, heq⟩
        · exact Or.inl (Or.inr ⟨1, G.time e, [i, ℓ], .single he_prev hopen hne hend⟩)
        · right
          refine ⟨(e, i, ℓ), List.mem_filter.mpr ⟨G.mem_stageBatch.mpr ⟨ht, heq, hend⟩, by simp⟩,
            Or.inl rfl, hopen⟩
      | @step j ℓ k' t_prev vs' e hprev he hopen hend htime hfresh =>
        have hprev_stage : G.SimplePathIn (G.stageEdges D t) ω i j k' t_prev vs' := by
          have hres := hprev.restrict_le
          refine hres.mono ?_
          intro e' he'
          rw [Finset.mem_filter] at he'
          exact G.mem_stageEdges_of_lt_succ he (lt_of_le_of_lt he'.2 htime)
        rw [G.mem_stageEdges_succ] at he
        rcases he with he_prev | ⟨ht, heq⟩
        · exact Or.inl (Or.inr ⟨k' + 1, G.time e, vs' ++ [ℓ],
            .step hprev_stage he_prev hopen hend htime hfresh⟩)
        · right
          refine ⟨(e, j, ℓ), List.mem_filter.mpr ⟨G.mem_stageBatch.mpr ⟨ht, heq, hend⟩, by simp⟩,
            Or.inr ⟨k', t_prev, vs', hprev_stage⟩, hopen⟩
  long_step_sub t ℓ ω _ hlong := by
    rw [foldl_or_iff]
    rcases hlong with ⟨k, hk3, t_last, vs, hp⟩
    cases hp with
    | single => omega
    | @step j ℓ k' t_prev vs' e hprev he hopen hend htime hfresh =>
      have hk2 : 2 ≤ k' := by omega
      have hprev_stage : G.SimplePathIn (G.stageEdges D t) ω i j k' t_prev vs' := by
        have hres := hprev.restrict_le
        refine hres.mono ?_
        intro e' he'
        rw [Finset.mem_filter] at he'
        exact G.mem_stageEdges_of_lt_succ he (lt_of_le_of_lt he'.2 htime)
      rw [G.mem_stageEdges_succ] at he
      rcases he with he_prev | ⟨ht, heq⟩
      · exact Or.inl ⟨k' + 1, by omega, G.time e, vs' ++ [ℓ],
          .step hprev_stage he_prev hopen hend htime hfresh⟩
      · right
        have hji : j ≠ i := hprev_stage.ne_start
        refine ⟨(e, j, ℓ),
          List.mem_filter.mpr ⟨G.mem_stageBatch.mpr ⟨ht, heq, hend⟩, by simp [hji]⟩,
          ?_, hopen⟩
        by_cases hk_eq2 : k' = 2
        · subst hk_eq2
          exact Or.inl ⟨t_prev, vs', hprev_stage⟩
        · exact Or.inr ⟨k', by omega, t_prev, vs', hprev_stage⟩

/-- Raw full SI reach event from source `i` to target `ℓ` by deadline `D`:
existence of ANY strictly time-ordered open causal walk (of arbitrary length `≥ 0`) up to `D`. -/
def fullReachEvent (i ℓ : V) (D : ℝ) (ω : Fin m → Bool) : Prop :=
  ℓ = i ∨ ∃ k t_last, G.OpenWalkIn (G.stageEdges D (G.distinctTimesLe D).length) ω i ℓ k t_last

/-- Exact full SI reach probability `P(i ⇝ ℓ; D)` on raw `TemporalGraph`. -/
noncomputable def fullReachProb (p : Fin m → ℝ) (i ℓ : V) (D : ℝ) : ℝ :=
  bernProb p (G.fullReachEvent i ℓ D)

/-- Raw full walk reachability equals simple-path reachability at the final batch `B`. -/
theorem fullReachEvent_iff_stageReach (i ℓ : V) (D : ℝ) (ω : Fin m → Bool) :
    G.fullReachEvent i ℓ D ω ↔
      (G.toCertifiedStepSpec i D).reachEvent (G.distinctTimesLe D).length ℓ ω := by
  constructor
  · rintro (rfl | ⟨k, t_last, hw⟩)
    · exact Or.inl rfl
    · by_cases hli : ℓ = i
      · exact Or.inl hli
      · rcases hw.exists_simplePath hli with ⟨k', t', vs', _, hsp⟩
        exact Or.inr ⟨k', t', vs', hsp⟩
  · rintro (rfl | ⟨k, t_last, vs, hsp⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, t_last, hsp.toOpenWalkIn⟩

/-- Exact equivalence between `G.reachLe2Event i ℓ D` (Theorem `thm:twohop`) and existence of
a length-1 or length-2 `SimplePathIn` at the final batch `B`. -/
theorem reachLe2Event_iff_simple12 {i ℓ : V} (hli : ℓ ≠ i) (D : ℝ) (ω : Fin m → Bool) :
    G.reachLe2Event i ℓ D ω ↔
      (∃ t_last vs, G.SimplePathIn (G.stageEdges D (G.distinctTimesLe D).length) ω i ℓ 1 t_last vs) ∨
      (∃ t_last vs, G.SimplePathIn (G.stageEdges D (G.distinctTimesLe D).length) ω i ℓ 2 t_last vs) := by
  set B := (G.distinctTimesLe D).length
  constructor
  · rintro (⟨e, he, hopen⟩ | ⟨j, hji, hjl, e₁, he₁, e₂, he₂, htime, hopen₁, hopen₂⟩)
    · rw [G.mem_contactsOn] at he
      left
      exact ⟨G.time e, [i, ℓ],
        .single ((G.stageEdges_all D le_rfl).mpr he.1) hopen hli.symm he.2⟩
    · rw [G.mem_contactsOn] at he₁ he₂
      right
      have hfresh : ℓ ∉ ([i, j] : List V) := by simp [hli, hjl.symm]
      exact ⟨G.time e₂, [i, j] ++ [ℓ],
        .step (.single ((G.stageEdges_all D le_rfl).mpr he₁.1) hopen₁ hji.symm he₁.2)
          ((G.stageEdges_all D le_rfl).mpr he₂.1) hopen₂ he₂.2 htime hfresh⟩
  · rintro (⟨t_last, vs, hp⟩ | ⟨t_last, vs, hp⟩)
    · cases hp with
      | @single e _ he hopen _ hend =>
        left
        exact ⟨e, G.mem_contactsOn.mpr ⟨(G.stageEdges_all D le_rfl).mp he, hend⟩, hopen⟩
      | step hprev =>
        have := hprev.len_pos
        omega
    · cases hp with
      | @step j _ k' t_prev vs' e₂ hprev he₂ hopen₂ hend₂ htime hfresh =>
        cases hprev with
        | @single e₁ _ he₁ hopen₁ hne₁ hend₁ =>
          right
          have hjl : j ≠ ℓ := fun hEq => hfresh (by simp [hEq])
          exact ⟨j, hne₁.symm, hjl,
            e₁, G.mem_contactsOn.mpr ⟨(G.stageEdges_all D le_rfl).mp he₁, hend₁⟩,
            e₂, G.mem_contactsOn.mpr ⟨(G.stageEdges_all D le_rfl).mp he₂, hend₂⟩,
            htime, hopen₁, hopen₂⟩
        | step hprev' =>
          have := hprev'.len_pos
          omega

end Curvature.TemporalGraph
