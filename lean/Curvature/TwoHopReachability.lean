import Mathlib

/-!
# Exact Two-Hop Reachability & Branching–Saturation Decomposition
(Lemma `lem:first_exposure`, Theorem `thm:twohop`, Proposition `prop:factorization`)

This module constructs the exact finite product Bernoulli(`p`) probability space over
all contact-open assignments `ω : Fin m → Bool` on an arbitrary finite pairwise temporal
graph (with no tree assumption) and proves with zero `sorry`:

* Fundamental product-space independence lemmas (`prob_univ`, `prob_not`,
  `prob_disjoint_and`, `prob_disjoint_forall`, `prob_all_false_on`).
* **Lemma (`lem:first_exposure`)**:
  - `first_exposure_escape_explicit`: exact conditioning on the first open direct
    contact time `τ_j`, giving `Q_{jℓ}(D) = (1-p)^c + ∑_{a<c} p(1-p)^a (1-p)^{n_{jℓ}(t_a, D)}`.
  - `streaming_twohop_recurrence`: exact single-contact update
    `T_{jℓ}(t_e^+) = (1 - p) T_{jℓ}(t_e^-) + p u_1(j, t_e^-)`.
  - `batch_twohop_recurrence`: exact simultaneous-batch update with `p_b = 1 - (1 - p)^b`.
  - `three_node_twohop_counterexample`: `p * (1 - (1 - p)^2) = 3/8 < 7/16 = 1 - (1 - p^2)^2`
    at `p = 1/2`.
* **Theorem (`thm:twohop`)** (`exact_twohop_reachability`):
  `P_{≤2}(i → ℓ; D) = 1 - (1 - u_1(ℓ, D)) * ∏_{j ≠ i, ℓ} Q_{jℓ}(D)` on every finite
  pairwise temporal graph (cyclic or acyclic).
* **Proposition (`prop:factorization`)**:
  `twohop_union_bound` (`N_2 ≤ N_2^unsat`, `0 < K ≤ 1`) and
  `branching_saturation_decomposition` (`ln(N_2^shuf / N_2^orig) = S_cone - B_tree`).
-/

namespace Curvature

open scoped BigOperators
open Finset

/-! ### Exact Finite Product Bernoulli(`p`) Probability Space -/

/-- Bernoulli weight of a single contact outcome `b : Bool`. -/
def bernFactor (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernFactor_sum (p : ℝ) : bernFactor p true + bernFactor p false = 1 := by
  simp [bernFactor]

lemma bernFactor_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernFactor p b := by
  cases b <;> simp [bernFactor] <;> linarith

/-- Product Bernoulli weight of configuration `ω : Fin m → Bool` restricted to index subset `S`. -/
def bernWeight {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (ω : Fin m → Bool) : ℝ :=
  ∏ e ∈ S, bernFactor p (ω e)

lemma bernWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin m)) (ω : Fin m → Bool) : 0 ≤ bernWeight p S ω :=
  Finset.prod_nonneg fun e _ => bernFactor_nonneg hp0 hp1 (ω e)

lemma bernWeight_union_disjoint {m : ℕ} (p : ℝ) {S₁ S₂ : Finset (Fin m)}
    (hd : Disjoint S₁ S₂) (ω : Fin m → Bool) :
    bernWeight p (S₁ ∪ S₂) ω = bernWeight p S₁ ω * bernWeight p S₂ ω :=
  Finset.prod_union hd

/-- Exact probability of an event `P` on the product Bernoulli(`p`) space `{0,1}^m`. -/
noncomputable def bernProb {m : ℕ} (p : ℝ) (P : (Fin m → Bool) → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ ω : Fin m → Bool, if P ω then bernWeight p Finset.univ ω else 0

lemma bernProb_congr {m : ℕ} (p : ℝ) {P Q : (Fin m → Bool) → Prop}
    (h : ∀ ω, P ω ↔ Q ω) :
    bernProb p P = bernProb p Q := by
  classical
  unfold bernProb
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : P ω
  · rw [if_pos hp, if_pos ((h ω).mp hp)]
  · rw [if_neg hp, if_neg (mt (h ω).mpr hp)]

/-- An event `P` depends only on the coordinates in `S : Finset (Fin m)`. -/
def DependsOn {m : ℕ} (S : Finset (Fin m)) (P : (Fin m → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : Fin m → Bool, (∀ e ∈ S, ω₁ e = ω₂ e) → (P ω₁ ↔ P ω₂)

lemma DependsOn.mono {m : ℕ} {S₁ S₂ : Finset (Fin m)} (hsub : S₁ ⊆ S₂)
    {P : (Fin m → Bool) → Prop} (hP : DependsOn S₁ P) : DependsOn S₂ P :=
  fun ω₁ ω₂ h => hP ω₁ ω₂ fun e he => h e (hsub he)

lemma DependsOn.not {m : ℕ} {S : Finset (Fin m)} {P : (Fin m → Bool) → Prop}
    (hP : DependsOn S P) : DependsOn S (fun ω => ¬ P ω) :=
  fun ω₁ ω₂ h => not_congr (hP ω₁ ω₂ h)

lemma DependsOn.and {m : ℕ} {S₁ S₂ : Finset (Fin m)} {P₁ P₂ : (Fin m → Bool) → Prop}
    (h1 : DependsOn S₁ P₁) (h2 : DependsOn S₂ P₂) :
    DependsOn (S₁ ∪ S₂) (fun ω => P₁ ω ∧ P₂ ω) := by
  intro ω₁ ω₂ h
  exact and_congr (h1 ω₁ ω₂ fun e he => h e (Finset.mem_union_left _ he))
                  (h2 ω₁ ω₂ fun e he => h e (Finset.mem_union_right _ he))

/-- Splice two configurations along a subset `S`: takes `ω₁` on `S` and `ω₂` outside `S`. -/
def spliceCfg {m : ℕ} (S : Finset (Fin m)) (ω₁ ω₂ : Fin m → Bool) : Fin m → Bool :=
  fun e => if e ∈ S then ω₁ e else ω₂ e

/-- Sum of `∏_{e ∈ S} f e (ω e)` over all functions `ω : S → Bool` equals `∏_{e ∈ S} (f e true + f e false)`. -/
theorem sum_bernWeight_sub {m : ℕ} (p : ℝ) (S : Finset (Fin m)) :
    ∑ ω : {e : Fin m // e ∈ S} → Bool, ∏ e : {e : Fin m // e ∈ S}, bernFactor p (ω e) = 1 := by
  rw [← Fintype.prod_sum (fun (e : {e : Fin m // e ∈ S}) (b : Bool) => bernFactor p b)]
  apply Finset.prod_eq_one
  intro e _
  rw [Fintype.sum_bool, bernFactor_sum]

/-- Total probability of the product Bernoulli space equals `1`. -/
theorem bernProb_univ {m : ℕ} (p : ℝ) :
    ∑ ω : Fin m → Bool, bernWeight p Finset.univ ω = 1 := by
  unfold bernWeight
  have h := Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => bernFactor p b)
  rw [← h]
  apply Finset.prod_eq_one
  intro e _
  rw [Fintype.sum_bool, bernFactor_sum]

theorem bernProb_true {m : ℕ} (p : ℝ) :
    bernProb (m := m) p (fun _ => True) = 1 := by
  simpa [bernProb] using bernProb_univ (m := m) p

theorem bernProb_false {m : ℕ} (p : ℝ) :
    bernProb (m := m) p (fun _ => False) = 0 := by
  simp [bernProb]

theorem bernProb_not {m : ℕ} (p : ℝ) (P : (Fin m → Bool) → Prop) :
    bernProb p (fun ω => ¬ P ω) = 1 - bernProb p P := by
  classical
  have hadd : bernProb p P + bernProb p (fun ω => ¬ P ω) = 1 := by
    unfold bernProb
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ ω : Fin m → Bool,
        (letI := Classical.decPred P; if P ω then bernWeight p Finset.univ ω else 0) +
          (letI := Classical.decPred (fun ω => ¬ P ω); if ¬ P ω then bernWeight p Finset.univ ω else 0) =
        bernWeight p Finset.univ ω := by
      intro ω
      by_cases h : P ω
      · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
      · rw [if_neg h, if_pos h, zero_add]
    rw [Finset.sum_congr rfl fun ω _ => hpt ω]
    exact bernProb_univ p
  linarith

theorem bernProb_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin m → Bool) → Prop) : 0 ≤ bernProb p P := by
  classical
  unfold bernProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact bernWeight_nonneg hp0 hp1 Finset.univ ω
  · exact le_rfl

theorem bernProb_mono {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : (Fin m → Bool) → Prop}
    (himp : ∀ ω, P ω → Q ω) : bernProb p P ≤ bernProb p Q := by
  classical
  unfold bernProb
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · simp [hP, himp ω hP]
  · simp only [hP, ite_false]
    split_ifs
    · exact bernWeight_nonneg hp0 hp1 Finset.univ ω
    · exact le_rfl

theorem bernProb_le_one {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin m → Bool) → Prop) : bernProb p P ≤ 1 := by
  rw [← bernProb_true (m := m) p]
  exact bernProb_mono hp0 hp1 fun _ _ => trivial

theorem bernProb_union_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : (Fin m → Bool) → Prop) :
    bernProb p (fun ω => P ω ∨ Q ω) ≤ bernProb p P + bernProb p Q := by
  classical
  unfold bernProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hw := bernWeight_nonneg hp0 hp1 Finset.univ ω
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]
  linarith

theorem bernProb_disjoint_or {m : ℕ} (p : ℝ)
    {P Q : (Fin m → Bool) → Prop}
    (hd : ∀ ω, ¬ (P ω ∧ Q ω)) :
    bernProb p (fun ω => P ω ∨ Q ω) = bernProb p P + bernProb p Q := by
  classical
  unfold bernProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hP : P ω
  · have hQ : ¬ Q ω := fun h => hd ω ⟨hP, h⟩
    simp [hP, hQ]
  · by_cases hQ : Q ω <;> simp [hP, hQ]

/-- Splitting equivalence `(Fin m → Bool) ≃ (S → Bool) × (Sᶜ → Bool)` for exact factorization
over disjoint coordinate subsets. -/
private def splitEquiv {m : ℕ} (S : Finset (Fin m)) :
    (Fin m → Bool) ≃ ({e : Fin m // e ∈ S} → Bool) × ({e : Fin m // e ∉ S} → Bool) where
  toFun ω := (fun e => ω e.1, fun e => ω e.1)
  invFun p e := if h : e ∈ S then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩
  left_inv ω := by ext e; by_cases h : e ∈ S <;> simp [h]
  right_inv p := by
    ext ⟨e, he⟩
    · simp [he]
    · simp [he]

private lemma prod_univ_split {m : ℕ} (S : Finset (Fin m)) (f : Fin m → ℝ) :
    ∏ e : Fin m, f e =
      (∏ e : {e : Fin m // e ∈ S}, f e.1) * (∏ e : {e : Fin m // e ∉ S}, f e.1) := by
  have hunion : (Finset.univ : Finset (Fin m)) = S ∪ Sᶜ := (Finset.union_compl S).symm
  rw [hunion, Finset.prod_union disjoint_compl_right]
  congr 1
  · exact (Finset.prod_coe_sort S f).symm
  · have hc : ∀ e : Fin m, e ∈ Sᶜ ↔ e ∉ S := fun e => Finset.mem_compl
    rw [← Finset.prod_coe_sort Sᶜ f]
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight hc) _ _ (fun _ => rfl)

/-- Marginalization lemma: if `P` depends only on `S`, then `bernProb p P` equals the restricted
sum over `{e // e ∈ S} → Bool`. -/
theorem bernProb_eq_sum_restricted {m : ℕ} (p : ℝ) (S : Finset (Fin m))
    (P : (Fin m → Bool) → Prop) (hP : DependsOn S P) :
    letI := Classical.decPred P
    bernProb p P =
      ∑ ω₁ : {e : Fin m // e ∈ S} → Bool,
        if P (fun e => if h : e ∈ S then ω₁ ⟨e, h⟩ else false)
        then ∏ e : {e : Fin m // e ∈ S}, bernFactor p (ω₁ e)
        else 0 := by
  classical
  unfold bernProb bernWeight
  rw [Fintype.sum_equiv (splitEquiv S) _ (fun pair =>
      if P ((splitEquiv S).symm pair)
      then (∏ e : {e : Fin m // e ∈ S}, bernFactor p (pair.1 e)) *
           (∏ e : {e : Fin m // e ∉ S}, bernFactor p (pair.2 e))
      else 0)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ω₁ _
    have hPeq : ∀ ω₂ : {e : Fin m // e ∉ S} → Bool,
        P ((splitEquiv S).symm (ω₁, ω₂)) ↔
          P (fun e => if h : e ∈ S then ω₁ ⟨e, h⟩ else false) := by
      intro ω₂
      apply hP
      intro e he
      simp [splitEquiv, he]
    simp_rw [hPeq]
    by_cases hcond : P (fun e => if h : e ∈ S then ω₁ ⟨e, h⟩ else false)
    · simp only [hcond, ite_true, ← Finset.mul_sum]
      have hsum2 : ∑ ω₂ : {e : Fin m // e ∉ S} → Bool,
          ∏ e : {e : Fin m // e ∉ S}, bernFactor p (ω₂ e) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : {e : Fin m // e ∉ S}) (b : Bool) => bernFactor p b)]
        apply Finset.prod_eq_one
        intro e _
        rw [Fintype.sum_bool, bernFactor_sum]
      rw [hsum2, mul_one]
    · simp [hcond]
  · intro ω
    have hleft : (splitEquiv S).symm (splitEquiv S ω) = ω := (splitEquiv S).left_inv ω
    rw [hleft, prod_univ_split S (fun e => bernFactor p (ω e))]
    rfl

/-- **Exact independence of events supported on disjoint contact subsets.** -/
theorem bernProb_disjoint_and {m : ℕ} (p : ℝ)
    {S₁ S₂ : Finset (Fin m)} (hd : Disjoint S₁ S₂)
    {P₁ P₂ : (Fin m → Bool) → Prop}
    (h1 : DependsOn S₁ P₁) (h2 : DependsOn S₂ P₂) :
    bernProb p (fun ω => P₁ ω ∧ P₂ ω) = bernProb p P₁ * bernProb p P₂ := by
  classical
  have h2' : DependsOn S₁ᶜ P₂ := h2.mono (Finset.subset_compl_iff_disjoint_left.mpr hd)
  unfold bernProb bernWeight
  rw [Fintype.sum_equiv (splitEquiv S₁) _ (fun pair =>
      (if P₁ (fun e => if h : e ∈ S₁ then pair.1 ⟨e, h⟩ else false)
       then ∏ e : {e : Fin m // e ∈ S₁}, bernFactor p (pair.1 e) else 0) *
      (if P₂ (fun e => if h : e ∉ S₁ then pair.2 ⟨e, h⟩ else false)
       then ∏ e : {e : Fin m // e ∉ S₁}, bernFactor p (pair.2 e) else 0))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · exact (bernProb_eq_sum_restricted p S₁ P₁ h1).symm
    · have hc : ∀ e : Fin m, e ∈ S₁ᶜ ↔ e ∉ S₁ := fun e => Finset.mem_compl
      change _ = bernProb p P₂
      rw [bernProb_eq_sum_restricted p S₁ᶜ P₂ h2']
      symm
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.subtypeEquivRight hc) (Equiv.refl Bool)) _ _ ?_
      intro ω₂
      have hP2eq :
          P₂ (fun e => if h : e ∈ S₁ᶜ then ω₂ ⟨e, h⟩ else false) ↔
            P₂ (fun e => if h : e ∉ S₁ then (Equiv.arrowCongr (Equiv.subtypeEquivRight hc) (Equiv.refl Bool) ω₂) ⟨e, h⟩ else false) := by
        apply h2'
        intro e he
        have hnot : e ∉ S₁ := (hc e).mp he
        simp only [he, hnot, dite_true, Equiv.arrowCongr_apply]
        rfl
      by_cases hcond : P₂ (fun e => if h : e ∈ S₁ᶜ then ω₂ ⟨e, h⟩ else false)
      · have hcond' := hP2eq.mp hcond
        rw [if_pos hcond, if_pos hcond']
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight hc) _ _ (fun ⟨e, he⟩ => by
          simp only [Equiv.arrowCongr_apply]
          rfl)
      · have hcond' : ¬ P₂ (fun e => if h : e ∉ S₁ then (Equiv.arrowCongr (Equiv.subtypeEquivRight hc) (Equiv.refl Bool) ω₂) ⟨e, h⟩ else false) :=
          fun hc2 => hcond (hP2eq.mpr hc2)
        rw [if_neg hcond, if_neg hcond']
  · intro ω
    have hP1 : P₁ ω ↔ P₁ (fun e => if h : e ∈ S₁ then ω e else false) :=
      h1 ω _ fun e he => by simp [he]
    have hP2 : P₂ ω ↔ P₂ (fun e => if h : e ∉ S₁ then ω e else false) :=
      h2' ω _ fun e he => by
        have hnot : e ∉ S₁ := Finset.mem_compl.mp he
        simp [hnot]
    rw [prod_univ_split S₁ (fun e => bernFactor p (ω e))]
    dsimp only [splitEquiv, Equiv.coe_fn_mk]
    by_cases a : P₁ ω <;> by_cases b : P₂ ω
    · have ha' : P₁ (fun e => if h : e ∈ S₁ then ω e else false) := hP1.mp a
      have hb' : P₂ (fun e => if h : e ∉ S₁ then ω e else false) := hP2.mp b
      rw [if_pos ha', if_pos hb', if_pos ⟨a, b⟩]
    · have ha' : P₁ (fun e => if h : e ∈ S₁ then ω e else false) := hP1.mp a
      have hb' : ¬ P₂ (fun e => if h : e ∉ S₁ then ω e else false) := mt hP2.mpr b
      rw [if_pos ha', if_neg hb', if_neg (fun h => b h.2), mul_zero]
    · have ha' : ¬ P₁ (fun e => if h : e ∈ S₁ then ω e else false) := mt hP1.mpr a
      have hb' : P₂ (fun e => if h : e ∉ S₁ then ω e else false) := hP2.mp b
      rw [if_neg ha', if_pos hb', if_neg (fun h => a h.1), zero_mul]
    · have ha' : ¬ P₁ (fun e => if h : e ∈ S₁ then ω e else false) := mt hP1.mpr a
      have hb' : ¬ P₂ (fun e => if h : e ∉ S₁ then ω e else false) := mt hP2.mpr b
      rw [if_neg ha', if_neg hb', if_neg (fun h => a h.1), mul_zero]

/-- Finite-product independence across pairwise disjoint contact subsets `S : ι → Finset (Fin m)`. -/
theorem bernProb_disjoint_forall {m : ℕ} {ι : Type*} [DecidableEq ι] (p : ℝ)
    (T : Finset ι) (S : ι → Finset (Fin m))
    (hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (S a) (S b))
    (P : ι → (Fin m → Bool) → Prop)
    (hdep : ∀ j ∈ T, DependsOn (S j) (P j)) :
    bernProb p (fun ω => ∀ j ∈ T, P j ω) = ∏ j ∈ T, bernProb p (P j) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [bernProb_true]
  | @insert a s ha ih =>
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (S x) (S y) :=
      fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hdep_s : ∀ j ∈ s, DependsOn (S j) (P j) :=
      fun j hj => hdep j (Finset.mem_insert_of_mem hj)
    have hdep_all : DependsOn (s.biUnion S) (fun ω => ∀ j ∈ s, P j ω) := by
      intro ω₁ ω₂ h
      constructor
      · intro h1 j hj
        exact (hdep_s j hj ω₁ ω₂ fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)).mp (h1 j hj)
      · intro h2 j hj
        exact (hdep_s j hj ω₁ ω₂ fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)).mpr (h2 j hj)
    have hdisj_a : Disjoint (S a) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    have hiff : ∀ ω, (∀ j ∈ insert a s, P j ω) ↔ (P a ω ∧ ∀ j ∈ s, P j ω) := by
      intro ω; simp [Finset.mem_insert]
    rw [bernProb_congr p hiff,
        bernProb_disjoint_and p hdisj_a (hdep a (Finset.mem_insert_self a s)) hdep_all,
        ih hdisj_s hdep_s, Finset.prod_insert ha]

/-- Probability that all contacts in subset `S` are closed equals `(1 - p)^|S|`. -/
theorem bernProb_all_false_on {m : ℕ} (p : ℝ) (S : Finset (Fin m)) :
    bernProb p (fun ω => ∀ e ∈ S, ω e = false) = (1 - p) ^ S.card := by
  have hdep : ∀ e ∈ S, DependsOn ({e} : Finset (Fin m)) (fun ω => ω e = false) := by
    intro e _ ω₁ ω₂ h
    dsimp only
    rw [h e (Finset.mem_singleton_self e)]
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint ({a} : Finset (Fin m)) {b} :=
    fun a _ b _ hab => Finset.disjoint_singleton.mpr hab
  rw [bernProb_disjoint_forall p S (fun e => {e}) hdisj (fun e ω => ω e = false) hdep]
  have hsingle : ∀ e ∈ S, bernProb p (fun ω => ω e = false) = 1 - p := by
    intro e _
    rw [bernProb_eq_sum_restricted p {e} (fun ω => ω e = false) (hdep e (by assumption))]
    have huniv :
        (∑ ω₁ : {x : Fin m // x ∈ ({e} : Finset (Fin m))} → Bool,
          if (if h : e ∈ ({e} : Finset (Fin m)) then ω₁ ⟨e, h⟩ else false) = false
          then ∏ x : {x : Fin m // x ∈ ({e} : Finset (Fin m))}, bernFactor p (ω₁ x)
          else 0) = 1 - p := by
      let eqv : ({x : Fin m // x ∈ ({e} : Finset (Fin m))} → Bool) ≃ Bool :=
        { toFun := fun f => f ⟨e, Finset.mem_singleton_self e⟩
          invFun := fun b _ => b
          left_inv := fun f => by
            ext ⟨x, hx⟩
            have hxe : x = e := Finset.mem_singleton.mp hx
            subst hxe; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv eqv _ (fun b => if b = false then bernFactor p b else 0)]
      · rw [Fintype.sum_bool]; simp [bernFactor]
      · intro f
        have hmem : e ∈ ({e} : Finset (Fin m)) := Finset.mem_singleton_self e
        simp only [eqv, Equiv.coe_fn_mk, hmem, dite_true]
        have hprod : ∏ x : {x : Fin m // x ∈ ({e} : Finset (Fin m))}, bernFactor p (f x) =
            bernFactor p (f ⟨e, hmem⟩) := by
          rw [Fintype.prod_unique]
          rfl
        rw [hprod]
    rw [← huniv]
    apply Finset.sum_congr rfl
    intro ω₁ _
    dsimp only
    by_cases hc : (if h : e ∈ ({e} : Finset (Fin m)) then ω₁ ⟨e, h⟩ else false) = false
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  rw [Finset.prod_congr rfl hsingle, Finset.prod_const]

/-- Probability of at least one open contact in `S` equals `1 - (1 - p)^|S|`. -/
theorem bernProb_exists_true_on {m : ℕ} (p : ℝ) (S : Finset (Fin m)) :
    bernProb p (fun ω => ∃ e ∈ S, ω e = true) = 1 - (1 - p) ^ S.card := by
  have hiff : ∀ ω : Fin m → Bool, (∃ e ∈ S, ω e = true) ↔ ¬ (∀ e ∈ S, ω e = false) := by
    intro ω
    constructor
    · rintro ⟨e, he, ht⟩ hall; have := hall e he; simp [ht] at this
    · intro hnot
      by_contra hnone
      push Not at hnone
      apply hnot
      intro e he
      have := hnone e he
      cases hwe : ω e <;> simp [hwe] at this ⊢
  rw [bernProb_congr p hiff, bernProb_not, bernProb_all_false_on]

/-! ### Pairwise Temporal Graph Model & Exact Two-Hop Reachability (`thm:twohop`) -/

/-- A finite pairwise undirected temporal graph with `m` timestamped contacts. -/
structure TemporalGraph (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) where
  time : Fin m → ℝ
  u : Fin m → V
  v : Fin m → V
  loopless : ∀ e, u e ≠ v e

namespace TemporalGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

/-- Unordered endpoint pair `{u_e, v_e}` of contact `e`. -/
def edgePair (e : Fin m) : Finset V :=
  {G.u e, G.v e}

/-- All contacts on unordered pair `{x, y}` occurring at or before deadline `D`. -/
noncomputable def contactsOn (x y : V) (D : ℝ) : Finset (Fin m) :=
  letI := Classical.decPred (fun e : Fin m => G.time e ≤ D ∧ G.edgePair e = {x, y})
  Finset.univ.filter (fun e => G.time e ≤ D ∧ G.edgePair e = {x, y})

lemma mem_contactsOn {x y : V} {D : ℝ} {e : Fin m} :
    e ∈ G.contactsOn x y D ↔ G.time e ≤ D ∧ G.edgePair e = {x, y} := by
  unfold contactsOn
  simp

/-- Direct-contact activation event from source `i` to target `ℓ` by deadline `D`. -/
def directEvent (i ℓ : V) (D : ℝ) (ω : Fin m → Bool) : Prop :=
  ∃ e ∈ G.contactsOn i ℓ D, ω e = true

/-- Open strictly time-ordered two-hop path `i → j → ℓ` through intermediary `j` by deadline `D`. -/
def twoHopViaEvent (i j ℓ : V) (D : ℝ) (ω : Fin m → Bool) : Prop :=
  ∃ e₁ ∈ G.contactsOn i j D, ∃ e₂ ∈ G.contactsOn j ℓ D,
    G.time e₁ < G.time e₂ ∧ ω e₁ = true ∧ ω e₂ = true

/-- Existence of an open strictly time-ordered path of length `≤ 2` from `i` to `ℓ` by `D`. -/
def reachLe2Event (i ℓ : V) (D : ℝ) (ω : Fin m → Bool) : Prop :=
  G.directEvent i ℓ D ω ∨ ∃ j : V, j ≠ i ∧ j ≠ ℓ ∧ G.twoHopViaEvent i j ℓ D ω

/-- Direct activation probability `u_1(ℓ, D) = 1 - (1 - p)^{c_{iℓ}(D)}`. -/
noncomputable def u1 (p : ℝ) (i ℓ : V) (D : ℝ) : ℝ :=
  bernProb p (G.directEvent i ℓ D)

theorem u1_eq (p : ℝ) (i ℓ : V) (D : ℝ) :
    G.u1 p i ℓ D = 1 - (1 - p) ^ (G.contactsOn i ℓ D).card := by
  unfold u1 directEvent
  exact bernProb_exists_true_on p (G.contactsOn i ℓ D)

/-- Two-hop transmission probability through intermediary `j`: `T_{jℓ}(D)`. -/
noncomputable def T2 (p : ℝ) (i j ℓ : V) (D : ℝ) : ℝ :=
  bernProb p (G.twoHopViaEvent i j ℓ D)

/-- Two-hop escape probability through intermediary `j`: `Q_{jℓ}(D) = 1 - T_{jℓ}(D)`. -/
noncomputable def Q2 (p : ℝ) (i j ℓ : V) (D : ℝ) : ℝ :=
  1 - G.T2 p i j ℓ D

/-- Exact two-hop reachability probability `P_{≤2}(i → ℓ; D)`. -/
noncomputable def PLe2 (p : ℝ) (i ℓ : V) (D : ℝ) : ℝ :=
  bernProb p (G.reachLe2Event i ℓ D)

/-- Disjointness of contacts on distinct unordered pairs. -/
lemma contactsOn_disjoint_of_pair_ne {a b c d : V} (D : ℝ)
    (hne : ({a, b} : Finset V) ≠ {c, d}) :
    Disjoint (G.contactsOn a b D) (G.contactsOn c d D) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [G.mem_contactsOn] at he1 he2
  exact hne (he1.2.symm.trans he2.2)

omit [Fintype V] in
lemma pair_ne_of_not_mem {a b c d : V} (h : a ≠ c ∧ a ≠ d) :
    ({a, b} : Finset V) ≠ {c, d} := by
  intro heq
  have ha : a ∈ ({c, d} : Finset V) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact h.1 rfl
  · exact h.2 rfl

lemma directEvent_dependsOn (i ℓ : V) (D : ℝ) :
    DependsOn (G.contactsOn i ℓ D) (G.directEvent i ℓ D) := by
  intro ω₁ ω₂ h
  unfold directEvent
  constructor <;> rintro ⟨e, he, ht⟩
  · exact ⟨e, he, (h e he).symm.trans ht⟩
  · exact ⟨e, he, (h e he).trans ht⟩

lemma twoHopViaEvent_dependsOn (i j ℓ : V) (D : ℝ) :
    DependsOn (G.contactsOn i j D ∪ G.contactsOn j ℓ D) (G.twoHopViaEvent i j ℓ D) := by
  intro ω₁ ω₂ h
  unfold twoHopViaEvent
  constructor <;> rintro ⟨e₁, he₁, e₂, he₂, hlt, h1, h2⟩
  · exact ⟨e₁, he₁, e₂, he₂, hlt,
      (h e₁ (Finset.mem_union_left _ he₁)).symm.trans h1,
      (h e₂ (Finset.mem_union_right _ he₂)).symm.trans h2⟩
  · exact ⟨e₁, he₁, e₂, he₂, hlt,
      (h e₁ (Finset.mem_union_left _ he₁)).trans h1,
      (h e₂ (Finset.mem_union_right _ he₂)).trans h2⟩

/-- **Theorem (`thm:twohop` — Exact two-hop reachability on a pairwise temporal graph).**
Without any tree assumption, for any `ℓ ≠ i`,
`P_{≤2}(i → ℓ; D) = 1 - (1 - u_1(ℓ, D)) * ∏_{j ≠ i, ℓ} Q_{jℓ}(D)`. -/
theorem exact_twohop_reachability (p : ℝ) {i ℓ : V} (hiℓ : ℓ ≠ i) (D : ℝ) :
    G.PLe2 p i ℓ D =
      1 - (1 - G.u1 p i ℓ D) *
        ∏ j ∈ (Finset.univ.erase i).erase ℓ, G.Q2 p i j ℓ D := by
  classical
  let T : Finset V := (Finset.univ.erase i).erase ℓ
  let S_dir : Finset (Fin m) := G.contactsOn i ℓ D
  let S_via : V → Finset (Fin m) := fun j => G.contactsOn i j D ∪ G.contactsOn j ℓ D
  -- De Morgan equivalence for non-reachability
  have hnot_iff : ∀ ω : Fin m → Bool,
      ¬ G.reachLe2Event i ℓ D ω ↔
        (¬ G.directEvent i ℓ D ω ∧ ∀ j ∈ T, ¬ G.twoHopViaEvent i j ℓ D ω) := by
    intro ω
    unfold reachLe2Event
    simp only [not_or, not_exists, not_and, T, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hd, hall⟩
      exact ⟨hd, fun j ⟨hjℓ, hji⟩ => hall j hji hjℓ⟩
    · rintro ⟨hd, hall⟩
      exact ⟨hd, fun j hji hjℓ => hall j ⟨hjℓ, hji⟩⟩
  -- Pairwise disjointness of intermediary route edge sets
  have hdisj_via : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ → Disjoint (S_via j₁) (S_via j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hj1i : j₁ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1
    have hj1ℓ : j₁ ≠ ℓ := (Finset.mem_erase.mp hj₁).1
    have hj2i : j₂ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
    have hj2ℓ : j₂ ≠ ℓ := (Finset.mem_erase.mp hj₂).1
    dsimp [S_via]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := j₁) (b := i) (c := i) (d := j₂) ⟨hj1i, hne⟩ |>.imp_symm
        (by intro h; simp [Finset.pair_comm] at h ⊢; exact h)
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := i) (b := j₁) (c := j₂) (d := ℓ) ⟨hj2i.symm, hiℓ.symm⟩
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := ℓ) (b := j₁) (c := i) (d := j₂) ⟨hiℓ, hj2ℓ.symm⟩ |>.imp_symm
        (by intro h; simp [Finset.pair_comm] at h ⊢; exact h)
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := j₁) (b := ℓ) (c := j₂) (d := ℓ) ⟨hne, hj1ℓ⟩
  -- Disjointness of direct edge from all intermediary routes
  have hdisj_dir : Disjoint S_dir (T.biUnion S_via) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjℓ : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    dsimp [S_dir, S_via]
    rw [Finset.disjoint_union_right]
    constructor
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := ℓ) (b := i) (c := i) (d := j) ⟨hiℓ, hjℓ.symm⟩ |>.imp_symm
        (by intro h; simp [Finset.pair_comm] at h ⊢; exact h)
    · apply G.contactsOn_disjoint_of_pair_ne
      exact pair_ne_of_not_mem (a := i) (b := ℓ) (c := j) (d := ℓ) ⟨hji.symm, hiℓ.symm⟩
  have hdep_dir : DependsOn S_dir (fun ω => ¬ G.directEvent i ℓ D ω) :=
    (G.directEvent_dependsOn i ℓ D).not
  have hdep_via : ∀ j ∈ T, DependsOn (S_via j) (fun ω => ¬ G.twoHopViaEvent i j ℓ D ω) :=
    fun j _ => (G.twoHopViaEvent_dependsOn i j ℓ D).not
  have hdep_all_via : DependsOn (T.biUnion S_via) (fun ω => ∀ j ∈ T, ¬ G.twoHopViaEvent i j ℓ D ω) := by
    intro ω₁ ω₂ h
    constructor
    · intro h1 j hj
      exact (hdep_via j hj ω₁ ω₂ fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)).mp (h1 j hj)
    · intro h2 j hj
      exact (hdep_via j hj ω₁ ω₂ fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)).mpr (h2 j hj)
  -- Compute P(¬ reachLe2) and take complement
  have hnot_prob :
      bernProb p (fun ω => ¬ G.reachLe2Event i ℓ D ω) =
        (1 - G.u1 p i ℓ D) * ∏ j ∈ T, G.Q2 p i j ℓ D := by
    rw [bernProb_congr p hnot_iff,
        bernProb_disjoint_and p hdisj_dir hdep_dir hdep_all_via]
    congr 1
    · rw [bernProb_not]; rfl
    · have hprod := bernProb_disjoint_forall p T S_via hdisj_via
        (fun j ω => ¬ G.twoHopViaEvent i j ℓ D ω) hdep_via
      rw [hprod]
      apply Finset.prod_congr rfl
      intro j _
      rw [bernProb_not]; rfl
  have hcomp := bernProb_not p (G.reachLe2Event i ℓ D)
  unfold PLe2
  have heq_p : bernProb p (G.reachLe2Event i ℓ D) =
      1 - bernProb p (fun ω => ¬ G.reachLe2Event i ℓ D ω) := by linarith
  rw [heq_p, hnot_prob]

/-! ### Lemma `lem:first_exposure`: First-Exposure Conditioning & Streaming Recurrence -/

/-- Number of downstream contacts on `{j, ℓ}` strictly after time `t_a` and at or before `D`. -/
noncomputable def downstreamCountAfter (j ℓ : V) (t_a D : ℝ) : ℕ :=
  letI := Classical.decPred (fun e : Fin m => t_a < G.time e)
  ((G.contactsOn j ℓ D).filter (fun e => t_a < G.time e)).card

/-- **Lemma (`lem:first_exposure`, explicit chronological expansion `eq:supp_Q_exact`)**:
Given any chronological enumeration `e_0, ..., e_{c-1}` of `contactsOn G i j D`
(nondecreasing timestamps `t(e_0) ≤ ... ≤ t(e_{c-1})`, injective, exhaustive),
the exact two-hop escape probability through intermediary `j` is
`Q_{jℓ}(D) = (1 - p)^c + ∑_{a < c} p (1 - p)^a (1 - p)^{n_{jℓ}(t(e_a), D)}`. -/
theorem first_exposure_escape_explicit
    (p : ℝ) {i j ℓ : V} (hiℓ : ℓ ≠ i) (hji : j ≠ i) (_hjℓ : j ≠ ℓ) (D : ℝ)
    {c : ℕ} (enum : Fin c → Fin m)
    (hinj : Function.Injective enum)
    (hmem : ∀ e : Fin m, e ∈ G.contactsOn i j D ↔ ∃ a : Fin c, enum a = e)
    (hmono : ∀ a b : Fin c, a ≤ b → G.time (enum a) ≤ G.time (enum b)) :
    G.Q2 p i j ℓ D =
      (1 - p) ^ c +
        ∑ a : Fin c, p * (1 - p) ^ (a : ℕ) * (1 - p) ^ G.downstreamCountAfter j ℓ (G.time (enum a)) D := by
  classical
  -- Partition ¬ twoHopViaEvent into disjoint events by first open index a : Fin c (or none open)
  let NoneOpen : (Fin m → Bool) → Prop :=
    fun ω => ∀ e ∈ G.contactsOn i j D, ω e = false
  let FirstAtNoDown : Fin c → (Fin m → Bool) → Prop := fun a ω =>
    ((∀ b : Fin c, b < a → ω (enum b) = false) ∧ ω (enum a) = true) ∧
    (∀ e₂ ∈ (G.contactsOn j ℓ D).filter (fun e => G.time (enum a) < G.time e), ω e₂ = false)
  -- Equivalence: ¬ twoHopViaEvent ↔ NoneOpen ∨ ∃ a, FirstAtNoDown a
  have hpart : ∀ ω : Fin m → Bool,
      ¬ G.twoHopViaEvent i j ℓ D ω ↔ (NoneOpen ω ∨ ∃ a : Fin c, FirstAtNoDown a ω) := by
    intro ω
    constructor
    · intro hno
      by_cases hall : NoneOpen ω
      · exact Or.inl hall
      · right
        -- Pick minimum index a : Fin c with ω (enum a) = true
        have hex : ∃ a : Fin c, ω (enum a) = true := by
          by_contra hnone
          push Not at hnone
          apply hall
          intro e he
          obtain ⟨a, rfl⟩ := (hmem e).mp he
          have := hnone a
          cases hwe : ω (enum a) <;> simp [hwe] at this ⊢
        let S_open : Finset (Fin c) := Finset.univ.filter (fun a => ω (enum a) = true)
        have hne : S_open.Nonempty := by
          obtain ⟨a, ha⟩ := hex
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
        let a₀ := S_open.min' hne
        have ha₀_mem : a₀ ∈ S_open := Finset.min'_mem S_open hne
        have ha₀_true : ω (enum a₀) = true := (Finset.mem_filter.mp ha₀_mem).2
        refine ⟨a₀, ⟨?_, ha₀_true⟩, ?_⟩
        · intro b hba
          by_contra hbf
          have hbt : ω (enum b) = true := by cases h : ω (enum b) <;> simp [h] at hbf ⊢
          have hb_mem : b ∈ S_open := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbt⟩
          have hle : a₀ ≤ b := Finset.min'_le S_open b hb_mem
          exact not_le_of_gt hba hle
        · intro e₂ he₂
          rw [Finset.mem_filter] at he₂
          by_contra h2f
          have h2t : ω e₂ = true := by cases h : ω e₂ <;> simp [h] at h2f ⊢
          apply hno
          exact ⟨enum a₀, (hmem (enum a₀)).mpr ⟨a₀, rfl⟩, e₂, he₂.1, he₂.2, ha₀_true, h2t⟩
    · rintro (hnone | ⟨a, ⟨hprev, ha_true⟩, hdown⟩) ⟨e₁, he₁, e₂, he₂, hlt, h1t, h2t⟩
      · have := hnone e₁ he₁; simp [h1t] at this
      · obtain ⟨b, rfl⟩ := (hmem e₁).mp he₁
        have hab : a ≤ b := by
          by_contra hba
          have hlt_ba : b < a := not_le.mp hba
          have := hprev b hlt_ba
          simp [h1t] at this
        have hta_lt : G.time (enum a) < G.time e₂ :=
          lt_of_le_of_lt (hmono a b hab) hlt
        have := hdown e₂ (Finset.mem_filter.mpr ⟨he₂, hta_lt⟩)
        simp [h2t] at this
  -- Pairwise disjointness of NoneOpen and FirstAtNoDown a
  have hd_none_first : ∀ ω, ¬ (NoneOpen ω ∧ ∃ a : Fin c, FirstAtNoDown a ω) := by
    rintro ω ⟨hnone, a, ⟨_, hat⟩, _⟩
    have := hnone (enum a) ((hmem (enum a)).mpr ⟨a, rfl⟩)
    simp [hat] at this
  have hd_first : ∀ a b : Fin c, a ≠ b → ∀ ω, ¬ (FirstAtNoDown a ω ∧ FirstAtNoDown b ω) := by
    rintro a b hab ω ⟨⟨⟨hpa, hat⟩, _⟩, ⟨⟨hpb, hbt⟩, _⟩⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := hpb a hlt; simp [hat] at this
    · have := hpa b hgt; simp [hbt] at this
  -- Compute probability of NoneOpen
  have hcard_ij : (G.contactsOn i j D).card = c := by
    have heq : G.contactsOn i j D = Finset.univ.image enum := by
      ext e; simp [hmem]
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hp_none : bernProb p NoneOpen = (1 - p) ^ c := by
    unfold NoneOpen
    rw [bernProb_all_false_on, hcard_ij]
  -- Compute probability of FirstAtNoDown a for each a : Fin c
  have hdisj_ij_jl : Disjoint (G.contactsOn i j D) (G.contactsOn j ℓ D) := by
    apply G.contactsOn_disjoint_of_pair_ne
    exact pair_ne_of_not_mem (a := i) (b := j) (c := j) (d := ℓ) ⟨hji.symm, hiℓ.symm⟩
  have hp_first : ∀ a : Fin c,
      bernProb p (FirstAtNoDown a) =
        p * (1 - p) ^ (a : ℕ) * (1 - p) ^ G.downstreamCountAfter j ℓ (G.time (enum a)) D := by
    intro a
    let S_prev : Finset (Fin m) := (Finset.univ.filter (fun b : Fin c => b < a)).image enum
    let S_a : Finset (Fin m) := {enum a}
    let S_down : Finset (Fin m) := (G.contactsOn j ℓ D).filter (fun e => G.time (enum a) < G.time e)
    have hdisj_pa : Disjoint S_prev S_a := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨b, hb, heq⟩
      have hba : b = a := hinj heq
      subst hba
      exact lt_irrefl _ (Finset.mem_filter.mp hb).2
    have hsub_ij : S_prev ∪ S_a ⊆ G.contactsOn i j D := by
      intro e he
      rcases Finset.mem_union.mp he with hp | ha
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hmem (enum b)).mpr ⟨b, rfl⟩
      · rw [Finset.mem_singleton.mp ha]
        exact (hmem (enum a)).mpr ⟨a, rfl⟩
    have hdisj_up_down : Disjoint (S_prev ∪ S_a) S_down :=
      Disjoint.mono hsub_ij (Finset.filter_subset _ _) hdisj_ij_jl
    have hprev_iff : ∀ ω : Fin m → Bool,
        (∀ b : Fin c, b < a → ω (enum b) = false) ↔ (∀ e ∈ S_prev, ω e = false) := by
      intro ω
      simp [S_prev]
    have hdep_prev : DependsOn S_prev (fun ω => ∀ e ∈ S_prev, ω e = false) := by
      intro ω₁ ω₂ h; constructor <;> intro h1 e he
      · rw [← h e he]; exact h1 e he
      · rw [h e he]; exact h1 e he
    have hdep_a : DependsOn S_a (fun ω => ω (enum a) = true) := by
      intro ω₁ ω₂ h; dsimp only; rw [h (enum a) (Finset.mem_singleton_self _)]
    have hdep_down : DependsOn S_down (fun ω => ∀ e₂ ∈ S_down, ω e₂ = false) := by
      intro ω₁ ω₂ h; constructor <;> intro h1 e he
      · rw [← h e he]; exact h1 e he
      · rw [h e he]; exact h1 e he
    have hiff_a : ∀ ω : Fin m → Bool,
        FirstAtNoDown a ω ↔
          ((∀ e ∈ S_prev, ω e = false) ∧ ω (enum a) = true) ∧ (∀ e₂ ∈ S_down, ω e₂ = false) := by
      intro ω; unfold FirstAtNoDown; rw [hprev_iff]
    rw [bernProb_congr p hiff_a,
        bernProb_disjoint_and p hdisj_up_down (hdep_prev.and hdep_a) hdep_down,
        bernProb_disjoint_and p hdisj_pa hdep_prev hdep_a,
        bernProb_all_false_on, bernProb_all_false_on]
    -- Evaluate single-contact P(ω (enum a) = true) = p
    have hpa_val : bernProb p (fun ω => ω (enum a) = true) = p := by
      have h1 : ∀ ω : Fin m → Bool, ω (enum a) = true ↔ ∃ e ∈ S_a, ω e = true := by
        intro ω; simp [S_a]
      rw [bernProb_congr p h1, bernProb_exists_true_on]
      simp [S_a]
    -- Card of S_prev = a.val
    have hcard_prev : S_prev.card = (a : ℕ) := by
      rw [Finset.card_image_of_injective _ hinj]
      have hfilt : (Finset.univ.filter (fun b : Fin c => b < a)).card = (a : ℕ) := by
        have hbij : Finset.univ.filter (fun b : Fin c => b < a) =
            (Finset.range a.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) a.2⟩) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hlt; exact ⟨b.1, hlt, rfl⟩
          · rintro ⟨x, hx, hxb⟩; rw [← hxb]; exact hx
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro x y hxy; apply Subtype.ext; exact congrArg Fin.val hxy
      exact hfilt
    rw [hpa_val, hcard_prev]
    have hcard_down : S_down.card = G.downstreamCountAfter j ℓ (G.time (enum a)) D := by
      unfold downstreamCountAfter S_down; congr 1
    rw [hcard_down]
    ring
  -- Combine probabilities over disjoint partition
  have hsum_exists :
      bernProb p (fun ω => ∃ a : Fin c, FirstAtNoDown a ω) =
        ∑ a : Fin c, bernProb p (FirstAtNoDown a) := by
    have hgen : ∀ s : Finset (Fin c),
        bernProb p (fun ω => ∃ a ∈ s, FirstAtNoDown a ω) =
          ∑ a ∈ s, bernProb p (FirstAtNoDown a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [bernProb_false]
      | @insert a s ha ihs =>
        have h1 : ∀ ω, (∃ b ∈ insert a s, FirstAtNoDown b ω) ↔
            (FirstAtNoDown a ω ∨ ∃ b ∈ s, FirstAtNoDown b ω) := by
          intro ω; simp [Finset.mem_insert]
        have hdisj_as : ∀ ω, ¬ (FirstAtNoDown a ω ∧ ∃ b ∈ s, FirstAtNoDown b ω) := by
          rintro ω ⟨h1a, b, hbs, h1b⟩
          exact hd_first a b (fun h => ha (h ▸ hbs)) ω ⟨h1a, h1b⟩
        rw [bernProb_congr p h1, bernProb_disjoint_or p hdisj_as, ihs, Finset.sum_insert ha]
    have h2 : ∀ ω, (∃ a : Fin c, FirstAtNoDown a ω) ↔ ∃ a ∈ Finset.univ, FirstAtNoDown a ω := by
      intro ω; simp
    rw [bernProb_congr p h2, hgen Finset.univ]
  unfold Q2 T2
  rw [← bernProb_not, bernProb_congr p hpart, bernProb_disjoint_or p hd_none_first,
      hp_none, hsum_exists]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact hp_first a

/-- **Lemma (`lem:first_exposure`, streaming recurrence `eq:exact_twohop_rec`)**:
Adding a single new contact `e` on `(j, ℓ)` strictly after all prior contacts gives the exact
update `T_{jℓ}(t_e^+) = (1 - p) T_{jℓ}(t_e^-) + p u_1(j, t_e^-)`.
Proved abstractly on the product Bernoulli space for any pre-contact event `Prev` contained
in `Eligible` (since downstream success before `t_e` implies `τ_j < t_e`) and independent of
the new contact indicator `X_e` (with probability `p`). -/
theorem streaming_twohop_recurrence {m : ℕ} (p : ℝ)
    (e : Fin m) {Prev Eligible : (Fin m → Bool) → Prop}
    (hsub : ∀ ω, Prev ω → Eligible ω)
    (hPrev_dep : DependsOn ({e}ᶜ : Finset (Fin m)) Prev)
    (hElig_dep : DependsOn ({e}ᶜ : Finset (Fin m)) Eligible) :
    bernProb p (fun ω => Prev ω ∨ (Eligible ω ∧ ω e = true)) =
      (1 - p) * bernProb p Prev + p * bernProb p Eligible := by
  have hiff : ∀ ω : Fin m → Bool,
      (Prev ω ∨ (Eligible ω ∧ ω e = true)) ↔
        (Prev ω ∨ ((Eligible ω ∧ ¬ Prev ω) ∧ ω e = true)) := by
    intro ω; by_cases hP : Prev ω <;> simp [hP]
  have hdisj_ev : ∀ ω, ¬ (Prev ω ∧ ((Eligible ω ∧ ¬ Prev ω) ∧ ω e = true)) := by
    rintro ω ⟨hP, ⟨_, hnP⟩, _⟩; exact hnP hP
  have hdep_new : DependsOn ({e}ᶜ : Finset (Fin m)) (fun ω => Eligible ω ∧ ¬ Prev ω) := by
    intro ω₁ ω₂ h
    exact and_congr (hElig_dep ω₁ ω₂ h) (not_congr (hPrev_dep ω₁ ω₂ h))
  have hdep_e : DependsOn ({e} : Finset (Fin m)) (fun ω => ω e = true) := by
    intro ω₁ ω₂ h; dsimp only; rw [h e (Finset.mem_singleton_self e)]
  have hpe : bernProb p (fun ω => ω e = true) = p := by
    have h1 : ∀ ω : Fin m → Bool, ω e = true ↔ ∃ x ∈ ({e} : Finset (Fin m)), ω x = true := by
      intro ω; simp
    rw [bernProb_congr p h1, bernProb_exists_true_on]; simp
  have hdiff_prob : bernProb p (fun ω => Eligible ω ∧ ¬ Prev ω) =
      bernProb p Eligible - bernProb p Prev := by
    have hdisj2 : ∀ ω, ¬ (Prev ω ∧ (Eligible ω ∧ ¬ Prev ω)) := by
      rintro ω ⟨hP, _, hnP⟩; exact hnP hP
    have hunion : ∀ ω, (Prev ω ∨ (Eligible ω ∧ ¬ Prev ω)) ↔ Eligible ω := by
      intro ω
      by_cases hP : Prev ω
      · simp [hP, hsub ω hP]
      · simp [hP]
    have h := bernProb_disjoint_or p hdisj2
    rw [bernProb_congr p hunion] at h
    linarith
  rw [bernProb_congr p hiff, bernProb_disjoint_or p hdisj_ev,
      bernProb_disjoint_and p disjoint_compl_left hdep_new hdep_e,
      hdiff_prob, hpe]
  ring

/-- **Lemma (`lem:first_exposure`, simultaneous batch update)**:
For a simultaneous batch `B` of `b = |B|` independent contacts on `(j, ℓ)` disjoint from
pre-batch history, replacing `p` by `p_batch = 1 - (1 - p)^b` gives the exact update
`T_{jℓ}(t_e^+) = (1 - p_batch) T_{jℓ}(t_e^-) + p_batch u_1(j, t_e^-)`. -/
theorem batch_twohop_recurrence {m : ℕ} (p : ℝ)
    (B : Finset (Fin m)) {Prev Eligible : (Fin m → Bool) → Prop}
    (hsub : ∀ ω, Prev ω → Eligible ω)
    (hPrev_dep : DependsOn Bᶜ Prev)
    (hElig_dep : DependsOn Bᶜ Eligible) :
    let p_batch := 1 - (1 - p) ^ B.card
    bernProb p (fun ω => Prev ω ∨ (Eligible ω ∧ ∃ e ∈ B, ω e = true)) =
      (1 - p_batch) * bernProb p Prev + p_batch * bernProb p Eligible := by
  dsimp only
  have hiff : ∀ ω : Fin m → Bool,
      (Prev ω ∨ (Eligible ω ∧ ∃ e ∈ B, ω e = true)) ↔
        (Prev ω ∨ ((Eligible ω ∧ ¬ Prev ω) ∧ ∃ e ∈ B, ω e = true)) := by
    intro ω; by_cases hP : Prev ω <;> simp [hP]
  have hdisj_ev : ∀ ω, ¬ (Prev ω ∧ ((Eligible ω ∧ ¬ Prev ω) ∧ ∃ e ∈ B, ω e = true)) := by
    rintro ω ⟨hP, ⟨_, hnP⟩, _⟩; exact hnP hP
  have hdep_new : DependsOn Bᶜ (fun ω => Eligible ω ∧ ¬ Prev ω) := by
    intro ω₁ ω₂ h
    exact and_congr (hElig_dep ω₁ ω₂ h) (not_congr (hPrev_dep ω₁ ω₂ h))
  have hdep_B : DependsOn B (fun ω => ∃ e ∈ B, ω e = true) := by
    intro ω₁ ω₂ h
    constructor <;> rintro ⟨e, he, ht⟩
    · exact ⟨e, he, (h e he).symm.trans ht⟩
    · exact ⟨e, he, (h e he).trans ht⟩
  have hdiff_prob : bernProb p (fun ω => Eligible ω ∧ ¬ Prev ω) =
      bernProb p Eligible - bernProb p Prev := by
    have hdisj2 : ∀ ω, ¬ (Prev ω ∧ (Eligible ω ∧ ¬ Prev ω)) := by
      rintro ω ⟨hP, _, hnP⟩; exact hnP hP
    have hunion : ∀ ω, (Prev ω ∨ (Eligible ω ∧ ¬ Prev ω)) ↔ Eligible ω := by
      intro ω
      by_cases hP : Prev ω
      · simp [hP, hsub ω hP]
      · simp [hP]
    have h := bernProb_disjoint_or p hdisj2
    rw [bernProb_congr p hunion] at h
    linarith
  rw [bernProb_congr p hiff, bernProb_disjoint_or p hdisj_ev,
      bernProb_disjoint_and p disjoint_compl_left hdep_new hdep_B,
      hdiff_prob, bernProb_exists_true_on]
  ring

end TemporalGraph

/-! ### Canonical 3-Node Counterexample (`0.375` vs. flawed sweep `0.4375`) -/

/-- Exact 3-node counterexample from Section `supp:C2`:
`i = 0` contacts `j = 1` at `t = 1`, followed by two contacts `(1, 2)` at `t = 2, 3`.
At `p = 1/2`, the exact two-hop probability is `p * (1 - (1 - p)^2) = 3/8 = 0.375`,
strictly smaller than the flawed independent-sweep value `1 - (1 - p^2)^2 = 7/16 = 0.4375`. -/
theorem three_node_twohop_counterexample :
    let p : ℝ := 1 / 2
    let p_exact : ℝ := p * (1 - (1 - p) ^ 2)
    let p_flawed_sweep : ℝ := 1 - (1 - p ^ 2) ^ 2
    p_exact = 3 / 8 ∧ p_flawed_sweep = 7 / 16 ∧ p_exact < p_flawed_sweep := by
  norm_num

/-! ### Proposition `prop:factorization`: Branching–Saturation Decomposition -/

/-- Union bound `1 - (1 - p)^c ≤ p * c` for `0 ≤ p ≤ 1` (used in `N_2 ≤ N_2^unsat`). -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℕ) :
    1 - (1 - p) ^ c ≤ p * (c : ℝ) := by
  induction c with
  | zero => simp
  | succ k ih =>
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpow : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1p (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- **Proposition (`prop:factorization` — Branching–saturation decomposition).**
Writing `N_2^X = K^X * N_2^{unsat,X}` with positive reach and efficiency `K^X ∈ (0, 1]`,
defining `S_cone = ln(K^shuf / K^orig)` and `B_tree = ln(N_2^{unsat,orig} / N_2^{unsat,shuf})`
yields the exact algebraic identity `ln(N_2^shuf / N_2^orig) = S_cone - B_tree`. -/
theorem branching_saturation_decomposition
    {N2_orig N2_shuf N2_unsat_orig N2_unsat_shuf : ℝ}
    (h1 : 0 < N2_orig) (h2 : 0 < N2_shuf)
    (h3 : 0 < N2_unsat_orig) (h4 : 0 < N2_unsat_shuf) :
    let K_orig := N2_orig / N2_unsat_orig
    let K_shuf := N2_shuf / N2_unsat_shuf
    let S_cone := Real.log (K_shuf / K_orig)
    let B_tree := Real.log (N2_unsat_orig / N2_unsat_shuf)
    Real.log (N2_shuf / N2_orig) = S_cone - B_tree := by
  dsimp only
  have h1' : N2_orig ≠ 0 := ne_of_gt h1
  have h2' : N2_shuf ≠ 0 := ne_of_gt h2
  have h3' : N2_unsat_orig ≠ 0 := ne_of_gt h3
  have h4' : N2_unsat_shuf ≠ 0 := ne_of_gt h4
  have hKo : 0 < N2_orig / N2_unsat_orig := div_pos h1 h3
  have hKs : 0 < N2_shuf / N2_unsat_shuf := div_pos h2 h4
  rw [Real.log_div h2' h1',
      Real.log_div (ne_of_gt hKs) (ne_of_gt hKo),
      Real.log_div h2' h4',
      Real.log_div h1' h3',
      Real.log_div h3' h4']
  ring

/-- Efficiency range `0 < K ≤ 1` whenever `0 < N_2 ≤ N_2^unsat`. -/
theorem efficiency_K_bounds {N2 N2_unsat : ℝ} (hpos : 0 < N2) (hle : N2 ≤ N2_unsat) :
    0 < N2 / N2_unsat ∧ N2 / N2_unsat ≤ 1 := by
  have hu : 0 < N2_unsat := lt_of_lt_of_le hpos hle
  exact ⟨div_pos hpos hu, (div_le_one hu).mpr hle⟩

end Curvature
