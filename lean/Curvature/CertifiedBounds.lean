import Curvature.MathlibExt.ProductBernoulli
import Curvature.TwoHopReachability

/-!
# Certified Multi-Hop Reach Bounds and Reversal Certificate (Theorem `thm:certified`)

Built directly on `Curvature.MathlibExt.ProductBernoulli` and `Curvature.TwoHopReachability`,
this module formalizes the Boole–monotone propagation operator `Φ_p`, the exact
independent-contact union inequality `eq:supp_boole`, the inductive single-contact and
simultaneous-batch upper bounds on arbitrary-length (`ā_ℓ`) and length-`≥ 3` (`f̄_ℓ`)
causal paths, the certified reach sandwich `N_2^X ≤ E[N_SI^X] ≤ N_2^X + U_X`, and the
sufficient spreading-reversal certificate `N_2^X + U_X < N_2^Y → E[N_SI^X] < E[N_SI^Y]`.
-/

namespace Curvature

open scoped BigOperators
open Finset

/-! ### Monotone Propagation Operator `Φ_p` (`eq:supp_phi`) -/

/-- Boole–monotone update operator `Φ_p(x, y) = x + p * min(y, 1 - x)`. -/
def phiUpdate (p x y : ℝ) : ℝ :=
  x + p * min y (1 - x)

/-- Equivalent minimum representation (`eq:supp_phi`):
`Φ_p(x, y) = min(x + p * y, p + (1 - p) * x)` for `p ≥ 0`. -/
theorem phiUpdate_eq_min {p : ℝ} (hp0 : 0 ≤ p) (x y : ℝ) :
    phiUpdate p x y = min (x + p * y) (p + (1 - p) * x) := by
  unfold phiUpdate
  rcases le_total y (1 - x) with hle | hge
  · rw [min_eq_left hle, min_eq_left]
    nlinarith
  · rw [min_eq_right hge, min_eq_right]
    · ring
    · nlinarith

/-- Range preservation: `Φ_p` maps `[0, 1] × [0, 1]` into `[0, 1]` for `p ∈ [0, 1]`. -/
theorem phiUpdate_mem_unit {p x y : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) :
    0 ≤ phiUpdate p x y ∧ phiUpdate p x y ≤ 1 := by
  rw [phiUpdate_eq_min hp0]
  constructor
  · exact le_min (by nlinarith) (by nlinarith)
  · exact le_trans (min_le_right _ _) (by nlinarith)

/-- Monotonicity of `Φ_p` in BOTH arguments for `p ∈ [0, 1]`. -/
theorem phiUpdate_mono {p x₁ x₂ y₁ y₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    phiUpdate p x₁ y₁ ≤ phiUpdate p x₂ y₂ := by
  rw [phiUpdate_eq_min hp0, phiUpdate_eq_min hp0]
  exact min_le_min (by nlinarith) (by nlinarith)

/-! ### Exact Independent-Contact Update Inequality (`eq:supp_boole`) -/

/-- **Inequality (`eq:supp_boole`)**:
If pre-contact events `E` and `F` depend only on contacts other than `e`, then
`P(E ∪ (F ∩ {X_e = 1})) = P(E) + p * P(Eᶜ ∩ F) ≤ Φ_p(P(E), P(F))`. -/
theorem boole_independent_update {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Fin m) {E F : (Fin m → Bool) → Prop}
    (hE : DependsOn ({e}ᶜ : Finset (Fin m)) E)
    (hF : DependsOn ({e}ᶜ : Finset (Fin m)) F) :
    bernProb p (fun ω => E ω ∨ (F ω ∧ ω e = true)) =
      bernProb p E + p * bernProb p (fun ω => ¬ E ω ∧ F ω) ∧
    bernProb p (fun ω => E ω ∨ (F ω ∧ ω e = true)) ≤
      phiUpdate p (bernProb p E) (bernProb p F) := by
  have hiff : ∀ ω : Fin m → Bool,
      (E ω ∨ (F ω ∧ ω e = true)) ↔ (E ω ∨ ((¬ E ω ∧ F ω) ∧ ω e = true)) := by
    intro ω; by_cases h : E ω <;> simp [h]
  have hdisj_ev : ∀ ω, ¬ (E ω ∧ ((¬ E ω ∧ F ω) ∧ ω e = true)) := by
    rintro ω ⟨h1, ⟨hn1, _⟩, _⟩; exact hn1 h1
  have hdep_new : DependsOn ({e}ᶜ : Finset (Fin m)) (fun ω => ¬ E ω ∧ F ω) := by
    intro ω₁ ω₂ h
    exact and_congr (not_congr (hE ω₁ ω₂ h)) (hF ω₁ ω₂ h)
  have hdep_e : DependsOn ({e} : Finset (Fin m)) (fun ω => ω e = true) := by
    intro ω₁ ω₂ h; dsimp only; rw [h e (Finset.mem_singleton_self e)]
  have hpe : bernProb p (fun ω => ω e = true) = p := by
    have h1 : ∀ ω : Fin m → Bool, ω e = true ↔ ∃ x ∈ ({e} : Finset (Fin m)), ω x = true := by
      intro ω; simp
    rw [bernProb_congr p h1, bernProb_exists_true_on]; simp
  have heq :
      bernProb p (fun ω => E ω ∨ (F ω ∧ ω e = true)) =
        bernProb p E + p * bernProb p (fun ω => ¬ E ω ∧ F ω) := by
    rw [bernProb_congr p hiff, bernProb_disjoint_or p hdisj_ev,
        bernProb_disjoint_and p disjoint_compl_left hdep_new hdep_e, hpe]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold phiUpdate
  have hle_F : bernProb p (fun ω => ¬ E ω ∧ F ω) ≤ bernProb p F :=
    bernProb_mono hp0 hp1 fun _ h => h.2
  have hle_notE : bernProb p (fun ω => ¬ E ω ∧ F ω) ≤ 1 - bernProb p E := by
    rw [← bernProb_not]
    exact bernProb_mono hp0 hp1 fun _ h => h.1
  have hmin : bernProb p (fun ω => ¬ E ω ∧ F ω) ≤ min (bernProb p F) (1 - bernProb p E) :=
    le_min hle_F hle_notE
  nlinarith

/-- Inductive batch accumulation step: given a finite list of distinct contacts `es` disjoint
from the support of `E₀` and all sender events `F_k`, accumulating `E ← E ∨ (F_k ∧ X_{e_k} = 1)`
contact-by-contact preserves the `Φ_p` upper bound when sender events are frozen pre-batch. -/
theorem boole_batch_fold_bound {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S_pre : Finset (Fin m))
    (E₀ : (Fin m → Bool) → Prop) (hE₀ : DependsOn S_pre E₀) (a₀ : ℝ) (ha₀ : bernProb p E₀ ≤ a₀)
    (contacts : List (Fin m × ((Fin m → Bool) → Prop) × ℝ))
    (hnodup : (contacts.map Prod.fst).Nodup)
    (hdisj_pre : ∀ c ∈ contacts, c.1 ∉ S_pre)
    (hF_dep : ∀ c ∈ contacts, DependsOn S_pre c.2.1)
    (hF_ub : ∀ c ∈ contacts, bernProb p c.2.1 ≤ c.2.2) :
    let finalEvent : (Fin m → Bool) → Prop :=
      contacts.foldl (fun acc c => fun ω => acc ω ∨ (c.2.1 ω ∧ ω c.1 = true)) E₀
    let finalBound : ℝ :=
      contacts.foldl (fun b c => phiUpdate p b c.2.2) a₀
    bernProb p finalEvent ≤ finalBound := by
  -- Strengthen by induction on `contacts` tracking current support `S_cur`
  suffices hgen : ∀ (L : List (Fin m × ((Fin m → Bool) → Prop) × ℝ))
      (S_cur : Finset (Fin m)) (E_cur : (Fin m → Bool) → Prop) (a_cur : ℝ),
      DependsOn S_cur E_cur →
      bernProb p E_cur ≤ a_cur →
      (L.map Prod.fst).Nodup →
      (∀ c ∈ L, c.1 ∉ S_cur) →
      (∀ c ∈ L, DependsOn S_cur c.2.1) →
      (∀ c ∈ L, bernProb p c.2.1 ≤ c.2.2) →
      bernProb p (L.foldl (fun acc c => fun ω => acc ω ∨ (c.2.1 ω ∧ ω c.1 = true)) E_cur) ≤
        L.foldl (fun b c => phiUpdate p b c.2.2) a_cur by
    exact hgen contacts S_pre E₀ a₀ hE₀ ha₀ hnodup hdisj_pre hF_dep hF_ub
  intro L
  induction L with
  | nil =>
    intro _ _ _ _ ha _ _ _ _
    exact ha
  | cons c rest ih =>
    intro S_cur E_cur a_cur hE hle hnd hnot hFdep hFub
    simp only [List.foldl_cons]
    have hc_not : c.1 ∉ S_cur := hnot c (List.mem_cons_self ..)
    have hsub_compl : S_cur ⊆ ({c.1}ᶜ : Finset (Fin m)) := by
      intro x hx
      rw [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl; exact hc_not hx
    have hstep_le :
        bernProb p (fun ω => E_cur ω ∨ (c.2.1 ω ∧ ω c.1 = true)) ≤ phiUpdate p a_cur c.2.2 := by
      have hupd := (boole_independent_update hp0 hp1 c.1
        (hE.mono hsub_compl) ((hFdep c (List.mem_cons_self ..)).mono hsub_compl)).2
      exact le_trans hupd (phiUpdate_mono hp0 hp1 hle (hFub c (List.mem_cons_self ..)))
    have hE_next : DependsOn (insert c.1 S_cur) (fun ω => E_cur ω ∨ (c.2.1 ω ∧ ω c.1 = true)) := by
      intro ω₁ ω₂ h
      have h1 := hE ω₁ ω₂ fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 := hFdep c (List.mem_cons_self ..) ω₁ ω₂ fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h3 := h c.1 (Finset.mem_insert_self c.1 S_cur)
      simp [h1, h2, h3]
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine ih (insert c.1 S_cur) _ (phiUpdate p a_cur c.2.2) hE_next hstep_le hnd.2 ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hnot x (List.mem_cons_of_mem c hx)⟩
      intro hxc
      exact hnd.1 (List.mem_map.mpr ⟨x, hx, hxc⟩)
    · intro x hx
      exact (hFdep x (List.mem_cons_of_mem c hx)).mono (Finset.subset_insert c.1 S_cur)
    · intro x hx
      exact hFub x (List.mem_cons_of_mem c hx)

/-! ### Theorem `thm:certified`: Certified Multi-Hop Reachability Sandwich & Reversal -/

/-- Exact chronological-batch dynamic state for certified SI bounds.
At each timestamp batch `b`, `batchContacts b` lists ordered directed contact transmissions
`(e, j, ℓ)` occurring in batch `b`, where all contacts in batch `b` are disjoint from
pre-batch history and from each other. -/
structure CertifiedStepSpec (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) (i : V) where
  /-- Exact full-reach event `A_ℓ` at stage `t`. -/
  reachEvent : ℕ → V → (Fin m → Bool) → Prop
  /-- Exact `=2`-hop event `E_{=2}(ℓ)` at stage `t`. -/
  exactTwoHopEvent : ℕ → V → (Fin m → Bool) → Prop
  /-- Exact `≥3`-hop simple-path event `F_ℓ` at stage `t`. -/
  longPathEvent : ℕ → V → (Fin m → Bool) → Prop
  /-- Contact support strictly before stage `t`. -/
  preSupport : ℕ → Finset (Fin m)
  /-- List of ordered contact transmissions `(e, j, ℓ)` with `ℓ ≠ i` in batch `t`. -/
  batchAt : ℕ → List (Fin m × V × V)
  /-- Initial conditions at `t = 0`: only source `i` is reached, no length-`≥3` path exists. -/
  init_reach_source : ∀ ω, reachEvent 0 i ω
  init_reach_other : ∀ ℓ, ℓ ≠ i → ∀ ω, ¬ reachEvent 0 ℓ ω
  init_long : ∀ ℓ ω, ¬ longPathEvent 0 ℓ ω
  /-- Measurability / support of events before batch `t`. -/
  reach_dep : ∀ t ℓ, DependsOn (preSupport t) (reachEvent t ℓ)
  twohop_dep : ∀ t ℓ, DependsOn (preSupport t) (exactTwoHopEvent t ℓ)
  long_dep : ∀ t ℓ, DependsOn (preSupport t) (longPathEvent t ℓ)
  /-- Contacts targeting each fixed `ℓ` in batch `t` have distinct edge indices disjoint from `preSupport t`. -/
  batch_nodup_target : ∀ t ℓ, ((batchAt t).filter (fun c => c.2.2 = ℓ) |>.map Prod.fst).Nodup
  batch_disj_pre : ∀ t, ∀ c ∈ batchAt t, c.1 ∉ preSupport t
  /-- Causal path propagation containment for `A_ℓ` across batch `t` (no instantaneous multi-hop). -/
  reach_step_sub : ∀ t ℓ ω, reachEvent (t + 1) ℓ ω →
    ((batchAt t).filter (fun c => c.2.2 = ℓ)).foldl
      (fun acc c => fun ω' => acc ω' ∨ (reachEvent t c.2.1 ω' ∧ ω' c.1 = true))
      (reachEvent t ℓ) ω
  /-- Causal path propagation containment for `F_ℓ` (penultimate `j ≠ i` reached in `=2` or `≥3` hops). -/
  long_step_sub : ∀ t ℓ ω, ℓ ≠ i → longPathEvent (t + 1) ℓ ω →
    ((batchAt t).filter (fun c => c.2.2 = ℓ ∧ c.2.1 ≠ i)).foldl
      (fun acc c => fun ω' => acc ω' ∨ ((exactTwoHopEvent t c.2.1 ω' ∨ longPathEvent t c.2.1 ω') ∧ ω' c.1 = true))
      (longPathEvent t ℓ) ω

namespace CertifiedStepSpec

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {i : V} (S : CertifiedStepSpec V m i)

/-- Inductive Boole–monotone upper bound `ā_ℓ(t)` on full reach `P(A_ℓ(t))`. -/
def aBar (p : ℝ) : ℕ → V → ℝ
  | 0, ℓ => if ℓ = i then 1 else 0
  | t + 1, ℓ =>
      ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).foldl
        (fun b c => phiUpdate p b (aBar p t c.2.1))
        (aBar p t ℓ)

/-- Inductive Boole–monotone upper bound `f̄_ℓ(t)` on `≥3`-hop reach `P(F_ℓ(t))`,
driven by exact `p_{=2}(j, t) = bernProb p (exactTwoHopEvent t j)`. -/
noncomputable def fBar (p : ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | t + 1, ℓ =>
      if ℓ = i then 0
      else
        ((S.batchAt t).filter (fun c => c.2.2 = ℓ ∧ c.2.1 ≠ i)).foldl
          (fun b c => phiUpdate p b (min 1 (bernProb p (S.exactTwoHopEvent t c.2.1) + fBar p t c.2.1)))
          (fBar p t ℓ)

/-- **Inductive Proof of Full-Reach Upper Bound**: `P(A_ℓ(t)) ≤ ā_ℓ(t)` for all `t` and `ℓ`. -/
theorem prob_reach_le_aBar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) (ℓ : V) :
    bernProb p (S.reachEvent t ℓ) ≤ S.aBar p t ℓ := by
  induction t generalizing ℓ with
  | zero =>
    unfold aBar
    by_cases h : ℓ = i
    · subst h; simp [bernProb_le_one hp0 hp1]
    · simp only [h, ite_false]
      have hfalse : ∀ ω, S.reachEvent 0 ℓ ω ↔ False := fun ω => ⟨S.init_reach_other ℓ h ω, False.elim⟩
      rw [bernProb_congr p hfalse, bernProb_false]
  | succ t ih =>
    unfold aBar
    have hmono : bernProb p (S.reachEvent (t + 1) ℓ) ≤
        bernProb p (((S.batchAt t).filter (fun c => c.2.2 = ℓ)).foldl
          (fun acc c => fun ω' => acc ω' ∨ (S.reachEvent t c.2.1 ω' ∧ ω' c.1 = true))
          (S.reachEvent t ℓ)) :=
      bernProb_mono hp0 hp1 (S.reach_step_sub t ℓ)
    refine le_trans hmono ?_
    let L := ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).map
      (fun c => (c.1, S.reachEvent t c.2.1, S.aBar p t c.2.1))
    have hfold_ev :
        ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).foldl
          (fun acc c => fun ω' => acc ω' ∨ (S.reachEvent t c.2.1 ω' ∧ ω' c.1 = true))
          (S.reachEvent t ℓ) =
        L.foldl (fun acc c => fun ω' => acc ω' ∨ (c.2.1 ω' ∧ ω' c.1 = true)) (S.reachEvent t ℓ) := by
      simp [L, List.foldl_map]
    have hfold_ub :
        ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).foldl
          (fun b c => phiUpdate p b (S.aBar p t c.2.1)) (S.aBar p t ℓ) =
        L.foldl (fun b c => phiUpdate p b c.2.2) (S.aBar p t ℓ) := by
      simp [L, List.foldl_map]
    rw [hfold_ev, hfold_ub]
    apply boole_batch_fold_bound hp0 hp1 (S.preSupport t) (S.reachEvent t ℓ)
      (S.reach_dep t ℓ) (S.aBar p t ℓ) (ih ℓ) L
    · have hmap : L.map Prod.fst = ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).map Prod.fst := by
        simp [L, List.map_map]
      rw [hmap]
      exact S.batch_nodup_target t ℓ
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact S.batch_disj_pre t c (List.mem_filter.mp hc).1
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      exact S.reach_dep t c.2.1
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      exact ih c.2.1

/-- **Inductive Proof of Length-`≥3` Simple-Path Upper Bound**:
`P(F_ℓ(t)) ≤ f̄_ℓ(t)` for all `t` and all `ℓ ≠ i`. -/
theorem prob_long_le_fBar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) {ℓ : V} (hℓ : ℓ ≠ i) :
    bernProb p (S.longPathEvent t ℓ) ≤ S.fBar p t ℓ := by
  induction t generalizing ℓ with
  | zero =>
    unfold fBar
    have hfalse : ∀ ω, S.longPathEvent 0 ℓ ω ↔ False := fun ω => ⟨S.init_long ℓ ω, False.elim⟩
    rw [bernProb_congr p hfalse, bernProb_false]
  | succ t ih =>
    unfold fBar
    simp only [hℓ, ite_false]
    have hmono : bernProb p (S.longPathEvent (t + 1) ℓ) ≤
        bernProb p (((S.batchAt t).filter (fun c => c.2.2 = ℓ ∧ c.2.1 ≠ i)).foldl
          (fun acc c => fun ω' => acc ω' ∨ ((S.exactTwoHopEvent t c.2.1 ω' ∨ S.longPathEvent t c.2.1 ω') ∧ ω' c.1 = true))
          (S.longPathEvent t ℓ)) :=
      bernProb_mono hp0 hp1 (fun ω h => S.long_step_sub t ℓ ω hℓ h)
    refine le_trans hmono ?_
    let rawL := (S.batchAt t).filter (fun c => c.2.2 = ℓ ∧ c.2.1 ≠ i)
    let L := rawL.map (fun c =>
      (c.1,
       (fun ω => S.exactTwoHopEvent t c.2.1 ω ∨ S.longPathEvent t c.2.1 ω),
       min 1 (bernProb p (S.exactTwoHopEvent t c.2.1) + S.fBar p t c.2.1)))
    have hfold_ev :
        rawL.foldl
          (fun acc c => fun ω' => acc ω' ∨ ((S.exactTwoHopEvent t c.2.1 ω' ∨ S.longPathEvent t c.2.1 ω') ∧ ω' c.1 = true))
          (S.longPathEvent t ℓ) =
        L.foldl (fun acc c => fun ω' => acc ω' ∨ (c.2.1 ω' ∧ ω' c.1 = true)) (S.longPathEvent t ℓ) := by
      simp [L, List.foldl_map]
    have hfold_ub :
        rawL.foldl
          (fun b c => phiUpdate p b (min 1 (bernProb p (S.exactTwoHopEvent t c.2.1) + S.fBar p t c.2.1)))
          (S.fBar p t ℓ) =
        L.foldl (fun b c => phiUpdate p b c.2.2) (S.fBar p t ℓ) := by
      simp [L, List.foldl_map]
    rw [hfold_ev, hfold_ub]
    apply boole_batch_fold_bound hp0 hp1 (S.preSupport t) (S.longPathEvent t ℓ)
      (S.long_dep t ℓ) (S.fBar p t ℓ) (ih hℓ) L
    · have hmap : L.map Prod.fst = rawL.map Prod.fst := by simp [L, List.map_map]
      rw [hmap]
      have hsublist : rawL.Sublist ((S.batchAt t).filter (fun c => c.2.2 = ℓ)) := by
        -- rawL is filtering an extra predicate on top of c.2.2 = ℓ
        have heq : rawL = ((S.batchAt t).filter (fun c => c.2.2 = ℓ)).filter (fun c => c.2.1 ≠ i) := by
          simp [rawL, List.filter_filter, Bool.and_comm]
        rw [heq]
        exact List.filter_sublist
      exact (S.batch_nodup_target t ℓ).sublist (hsublist.map Prod.fst)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact S.batch_disj_pre t c (List.mem_filter.mp hc).1
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      intro ω₁ ω₂ h
      exact or_congr (S.twohop_dep t c.2.1 ω₁ ω₂ h) (S.long_dep t c.2.1 ω₁ ω₂ h)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      have hci : c.2.1 ≠ i := by
        have hmem := (List.mem_filter.mp hc).2
        simp only [decide_eq_true_eq] at hmem
        exact hmem.2
      exact le_min (bernProb_le_one hp0 hp1 _)
        (le_trans (bernProb_union_le hp0 hp1 _ _) (add_le_add le_rfl (ih hci)))

end CertifiedStepSpec

/-- **Theorem (`thm:certified`, equation `eq:certified_sandwich` — Certified multi-hop reach sandwich)**:
Whenever every target `ℓ ≠ i` satisfies:
  - `reachLe2 ℓ ⊆ reachAll ℓ` (every `≤2`-hop open path reaches `ℓ`),
  - `reachAll ℓ ⊆ reachLe2 ℓ ∪ longPath ℓ` (every reached node has a simple path of length `≤2` or `≥3`),
  - `P(reachAll ℓ) ≤ aBar ℓ` and `P(longPath ℓ) ≤ fBar ℓ`,
setting `b_ℓ = min(1, P_{≤2}(ℓ) + fBar ℓ, aBar ℓ)`,
`N_2 = 1 + ∑_{ℓ ≠ i} P_{≤2}(ℓ)`, `E[N_SI] = 1 + ∑_{ℓ ≠ i} P(reachAll ℓ)`, and
`U = ∑_{ℓ ≠ i} (b_ℓ - P_{≤2}(ℓ))` yields the exact certified sandwich
`N_2 ≤ E[N_SI] ≤ N_2 + U` with `0 ≤ U`. -/
theorem certified_multihop_sandwich
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V)
    (reachLe2 reachAll longPath : V → (Fin m → Bool) → Prop)
    (aBar fBar : V → ℝ)
    (h_lb : ∀ ℓ, ℓ ≠ i → ∀ ω, reachLe2 ℓ ω → reachAll ℓ ω)
    (h_cover : ∀ ℓ, ℓ ≠ i → ∀ ω, reachAll ℓ ω → reachLe2 ℓ ω ∨ longPath ℓ ω)
    (h_aBar : ∀ ℓ, ℓ ≠ i → bernProb p (reachAll ℓ) ≤ aBar ℓ)
    (h_fBar : ∀ ℓ, ℓ ≠ i → bernProb p (longPath ℓ) ≤ fBar ℓ) :
    let targets := Finset.univ.erase i
    let b : V → ℝ := fun ℓ => min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ))
    let N2 : ℝ := 1 + ∑ ℓ ∈ targets, bernProb p (reachLe2 ℓ)
    let EN_SI : ℝ := 1 + ∑ ℓ ∈ targets, bernProb p (reachAll ℓ)
    let U : ℝ := ∑ ℓ ∈ targets, (b ℓ - bernProb p (reachLe2 ℓ))
    N2 ≤ EN_SI ∧ EN_SI ≤ N2 + U ∧ 0 ≤ U := by
  dsimp only
  have htarget_lb : ∀ ℓ ∈ Finset.univ.erase i,
      bernProb p (reachLe2 ℓ) ≤ bernProb p (reachAll ℓ) := fun ℓ hℓ =>
    bernProb_mono hp0 hp1 (h_lb ℓ (Finset.mem_erase.mp hℓ).1)
  have htarget_ub : ∀ ℓ ∈ Finset.univ.erase i,
      bernProb p (reachAll ℓ) ≤ min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ)) := by
    intro ℓ hℓ
    have hne : ℓ ≠ i := (Finset.mem_erase.mp hℓ).1
    refine le_min (bernProb_le_one hp0 hp1 _) (le_min ?_ (h_aBar ℓ hne))
    calc
      bernProb p (reachAll ℓ)
          ≤ bernProb p (fun ω => reachLe2 ℓ ω ∨ longPath ℓ ω) :=
            bernProb_mono hp0 hp1 (h_cover ℓ hne)
      _ ≤ bernProb p (reachLe2 ℓ) + bernProb p (longPath ℓ) :=
            bernProb_union_le hp0 hp1 _ _
      _ ≤ bernProb p (reachLe2 ℓ) + fBar ℓ :=
            add_le_add le_rfl (h_fBar ℓ hne)
  have h1 : 1 + ∑ ℓ ∈ Finset.univ.erase i, bernProb p (reachLe2 ℓ) ≤
      1 + ∑ ℓ ∈ Finset.univ.erase i, bernProb p (reachAll ℓ) :=
    add_le_add le_rfl (Finset.sum_le_sum htarget_lb)
  have h2 : 1 + ∑ ℓ ∈ Finset.univ.erase i, bernProb p (reachAll ℓ) ≤
      (1 + ∑ ℓ ∈ Finset.univ.erase i, bernProb p (reachLe2 ℓ)) +
        ∑ ℓ ∈ Finset.univ.erase i,
          (min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ)) - bernProb p (reachLe2 ℓ)) := by
    have hsum_eq :
        (∑ ℓ ∈ Finset.univ.erase i, bernProb p (reachLe2 ℓ)) +
          ∑ ℓ ∈ Finset.univ.erase i,
            (min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ)) - bernProb p (reachLe2 ℓ)) =
        ∑ ℓ ∈ Finset.univ.erase i, min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ℓ _; ring
    linarith [Finset.sum_le_sum htarget_ub]
  have hU : 0 ≤ ∑ ℓ ∈ Finset.univ.erase i,
      (min 1 (min (bernProb p (reachLe2 ℓ) + fBar ℓ) (aBar ℓ)) - bernProb p (reachLe2 ℓ)) := by
    apply Finset.sum_nonneg
    intro ℓ hℓ
    linarith [htarget_lb ℓ hℓ, htarget_ub ℓ hℓ]
  exact ⟨h1, h2, hU⟩

/-- **Theorem (`thm:certified`, reversal certificate)**:
If two ensembles `X, Y` satisfy the certified sandwiches
`N_2^X ≤ E[N_SI^X] ≤ N_2^X + U_X` and `N_2^Y ≤ E[N_SI^Y] ≤ N_2^Y + U_Y`,
then `N_2^X + U_X < N_2^Y` certifies `E[N_SI^X] < E[N_SI^Y]`. -/
theorem certified_spreading_reversal
    {N2_X EN_X U_X N2_Y EN_Y : ℝ}
    (hX_ub : EN_X ≤ N2_X + U_X)
    (hY_lb : N2_Y ≤ EN_Y)
    (hcert : N2_X + U_X < N2_Y) :
    EN_X < EN_Y :=
  lt_of_le_of_lt hX_ub (lt_of_lt_of_le hcert hY_lb)

/-- Ensemble-averaged version of the certified sandwich: averaging pointwise bounds over
any nonnegative normalized weights preserves `N_2^X ≤ E[N_SI^X] ≤ N_2^X + U_X`. -/
theorem certified_sandwich_ensemble_average
    {ι : Type*} [Fintype ι] (w N2 EN U : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hsand : ∀ k, N2 k ≤ EN k ∧ EN k ≤ N2 k + U k) :
    (∑ k : ι, w k * N2 k) ≤ (∑ k : ι, w k * EN k) ∧
    (∑ k : ι, w k * EN k) ≤ (∑ k : ι, w k * N2 k) + (∑ k : ι, w k * U k) := by
  constructor
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsand k).1 (hw k)
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by
      have h := mul_le_mul_of_nonneg_left (hsand k).2 (hw k)
      linarith

end Curvature
