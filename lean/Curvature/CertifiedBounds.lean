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

/-!
### Direct Instantiation on Raw `TemporalGraph` Multi-Hop Causal Paths

This section closes the interface gap completely: given ANY finite pairwise temporal graph
`G : TemporalGraph V m`, source `i : V`, and deadline `D : ℝ`, we define raw strictly
time-ordered open causal walks (`OpenWalkIn`) and simple causal paths (`SimplePathIn`),
prove the cycle-shortcut equivalence (`fullReachEvent_iff_simpleReach`), construct the
exact chronological-batch instance `G.toCertifiedStepSpec i D : CertifiedStepSpec V m i`
with ZERO external assumptions, and deduce the unconditional raw-graph theorems:
* `TemporalGraph.certified_multihop_sandwich_exact`
* `TemporalGraph.certified_spreading_reversal_exact`
-/

namespace TemporalGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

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

/-- A strictly time-ordered open causal walk in edge subset `S` starting at `i`, ending at `ℓ`,
of length `k ≥ 1`, with last contact timestamp `t_last`. -/
inductive OpenWalkIn (S : Finset (Fin m)) (ω : Fin m → Bool) (i : V) : V → ℕ → ℝ → Prop
  | single {e : Fin m} {ℓ : V} (he : e ∈ S) (hopen : ω e = true)
      (hend : G.edgePair e = {i, ℓ}) :
      OpenWalkIn S ω i ℓ 1 (G.time e)
  | step {j ℓ : V} {k : ℕ} {t_prev : ℝ} {e : Fin m}
      (hprev : OpenWalkIn S ω i j k t_prev)
      (he : e ∈ S) (hopen : ω e = true)
      (hend : G.edgePair e = {j, ℓ})
      (htime : t_prev < G.time e) :
      OpenWalkIn S ω i ℓ (k + 1) (G.time e)

/-- A strictly time-ordered open *simple* causal path in edge subset `S` with vertex sequence `vs`,
starting at `i`, ending at `ℓ`, of length `k ≥ 1`, with last contact timestamp `t_last`. -/
inductive SimplePathIn (S : Finset (Fin m)) (ω : Fin m → Bool) (i : V) :
    V → ℕ → ℝ → List V → Prop
  | single {e : Fin m} {ℓ : V} (he : e ∈ S) (hopen : ω e = true)
      (hne : i ≠ ℓ) (hend : G.edgePair e = {i, ℓ}) :
      SimplePathIn S ω i ℓ 1 (G.time e) [i, ℓ]
  | step {j ℓ : V} {k : ℕ} {t_prev : ℝ} {vs : List V} {e : Fin m}
      (hprev : SimplePathIn S ω i j k t_prev vs)
      (he : e ∈ S) (hopen : ω e = true)
      (hend : G.edgePair e = {j, ℓ})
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

/-- Directed transmissions `(e, sender, target)` occurring in timestamp batch `t`. -/
noncomputable def stageBatch (D : ℝ) (t : ℕ) : List (Fin m × V × V) := by
  classical
  exact if h : t < (G.distinctTimesLe D).length then
    (Finset.univ.filter (fun e : Fin m => G.time e = (G.distinctTimesLe D)[t])).toList.flatMap
      (fun e => [(e, G.u e, G.v e), (e, G.v e, G.u e)])
  else []

lemma mem_stageBatch {D : ℝ} {t : ℕ} {c : Fin m × V × V} :
    c ∈ G.stageBatch D t ↔
      ∃ h : t < (G.distinctTimesLe D).length,
        G.time c.1 = (G.distinctTimesLe D)[t] ∧ G.edgePair c.1 = {c.2.1, c.2.2} := by
  classical
  unfold stageBatch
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
    unfold stageBatch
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
noncomputable def fullReachProb (p : ℝ) (i ℓ : V) (D : ℝ) : ℝ :=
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

/-- **Unconditional Raw-Graph Theorem (`thm:certified`, equation `eq:certified_sandwich`)**:
For EVERY finite pairwise temporal graph `G : TemporalGraph V m` (possibly cyclic, with
arbitrary simultaneous contact batches), source `i : V`, deadline `D : ℝ`, and `p ∈ [0, 1]`,
the exact two-hop reach `N_2` (Theorem `thm:twohop`), exact full SI expected reach `E[N_SI]`
over all strictly time-ordered causal walks of arbitrary length, and Boole–monotone
remainder `U` computed by `G.toCertifiedStepSpec i D` satisfy unconditionally:
`N_2 ≤ E[N_SI] ≤ N_2 + U` and `0 ≤ U`. -/
theorem certified_multihop_sandwich_exact
    (i : V) (D : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let S := G.toCertifiedStepSpec i D
    let B := (G.distinctTimesLe D).length
    let N2 := 1 + ∑ ℓ ∈ Finset.univ.erase i, G.PLe2 p i ℓ D
    let EN := 1 + ∑ ℓ ∈ Finset.univ.erase i, G.fullReachProb p i ℓ D
    let U  := ∑ ℓ ∈ Finset.univ.erase i,
      (min 1 (min (G.PLe2 p i ℓ D + S.fBar p B ℓ) (S.aBar p B ℓ)) - G.PLe2 p i ℓ D)
    N2 ≤ EN ∧ EN ≤ N2 + U ∧ 0 ≤ U := by
  dsimp only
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

/-- **Unconditional Raw-Graph Certified Spreading-Reversal Theorem**:
Given any two finite pairwise temporal graphs `G₁, G₂` (with arbitrary node sets, deadlines,
and cycles), if `N_2(G₁) + U(G₁) < N_2(G₂)`, then `E[N_SI(G₁)] < E[N_SI(G₂)]`. -/
theorem certified_spreading_reversal_exact
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {m₁ m₂ : ℕ}
    (G₁ : TemporalGraph V₁ m₁) (i₁ : V₁) (D₁ : ℝ)
    (G₂ : TemporalGraph V₂ m₂) (i₂ : V₂) (D₂ : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcert :
      (1 + ∑ ℓ ∈ Finset.univ.erase i₁, G₁.PLe2 p i₁ ℓ D₁) +
        (∑ ℓ ∈ Finset.univ.erase i₁,
          (min 1 (min (G₁.PLe2 p i₁ ℓ D₁ + (G₁.toCertifiedStepSpec i₁ D₁).fBar p (G₁.distinctTimesLe D₁).length ℓ)
            ((G₁.toCertifiedStepSpec i₁ D₁).aBar p (G₁.distinctTimesLe D₁).length ℓ)) - G₁.PLe2 p i₁ ℓ D₁)) <
      (1 + ∑ ℓ ∈ Finset.univ.erase i₂, G₂.PLe2 p i₂ ℓ D₂)) :
    (1 + ∑ ℓ ∈ Finset.univ.erase i₁, G₁.fullReachProb p i₁ ℓ D₁) <
      (1 + ∑ ℓ ∈ Finset.univ.erase i₂, G₂.fullReachProb p i₂ ℓ D₂) := by
  have h1 := G₁.certified_multihop_sandwich_exact i₁ D₁ hp0 hp1
  have h2 := G₂.certified_multihop_sandwich_exact i₂ D₂ hp0 hp1
  exact certified_spreading_reversal h1.2.1 h2.1 hcert

end TemporalGraph

end Curvature
