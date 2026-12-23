import Mathlib

/-!
# Exact Finite Product Bernoulli Probability Space (`Curvature.MathlibExt.ProductBernoulli`)

Self-contained construction of the finite product Bernoulli probability space with
event-specific parameters `p e`, Boolean configurations `ω : Fin m → Bool`, together with coordinate-support predicates
`DependsOn S P` and exact factorization/independence theorems over disjoint coordinate sets.

The update `bernProb_fresh_union` is shared by:
* `Curvature.Reach.TwoHop` (Lemma `lem:first_exposure`, Theorem `thm:twohop`)
* `Curvature.Reach.Propagation` (Theorem `thm:certified`: Boole–monotone updates & multi-hop sandwich)

Main reusable results:
* `bernFactor`, `bernWeight`, `bernProb`, `DependsOn`, `spliceCfg`.
* Probability axioms: `bernProb_univ`, `bernProb_true`, `bernProb_false`, `bernProb_not`,
  `bernProb_nonneg`, `bernProb_mono`, `bernProb_le_one`, `bernProb_union_le`,
  `bernProb_disjoint_or`.
* Exact marginalization & coordinate-disjoint independence:
  `bernProb_eq_sum_restricted`, `bernProb_disjoint_and`, `bernProb_disjoint_forall`.
* Cylinder tail probabilities: `bernProb_all_false_on`, `bernProb_exists_true_on`.
-/

namespace Curvature

open scoped BigOperators
open Finset

/-- Bernoulli weight of a single coordinate outcome `b : Bool`. -/
def bernFactor (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernFactor_sum (p : ℝ) : bernFactor p true + bernFactor p false = 1 := by
  simp [bernFactor]

lemma bernFactor_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernFactor p b := by
  cases b <;> simp [bernFactor] <;> linarith

/-- Product Bernoulli weight of configuration `ω : Fin m → Bool` restricted to index subset `S`. -/
def bernWeight {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (ω : Fin m → Bool) : ℝ :=
  ∏ e ∈ S, bernFactor (p e) (ω e)

lemma bernWeight_nonneg {m : ℕ} {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin m)) (ω : Fin m → Bool) : 0 ≤ bernWeight p S ω :=
  Finset.prod_nonneg fun e _ => bernFactor_nonneg (hp0 e) (hp1 e) (ω e)

lemma bernWeight_union_disjoint {m : ℕ} (p : Fin m → ℝ) {S₁ S₂ : Finset (Fin m)}
    (hd : Disjoint S₁ S₂) (ω : Fin m → Bool) :
    bernWeight p (S₁ ∪ S₂) ω = bernWeight p S₁ ω * bernWeight p S₂ ω :=
  Finset.prod_union hd

/-- Exact probability of an event `P` on the product Bernoulli space `{0,1}^m`. -/
noncomputable def bernProb {m : ℕ} (p : Fin m → ℝ) (P : (Fin m → Bool) → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ ω : Fin m → Bool, if P ω then bernWeight p Finset.univ ω else 0

lemma bernProb_congr {m : ℕ} (p : Fin m → ℝ) {P Q : (Fin m → Bool) → Prop}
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

/-- Sum of `∏_{e ∈ S} bernFactor (p e) (ω e)` over all functions `ω : S → Bool` equals `1`. -/
theorem sum_bernWeight_sub {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ ω : {e : Fin m // e ∈ S} → Bool, ∏ e : {e : Fin m // e ∈ S}, bernFactor (p e) (ω e) = 1 := by
  rw [← Fintype.prod_sum (fun (e : {e : Fin m // e ∈ S}) (b : Bool) => bernFactor (p e) b)]
  apply Finset.prod_eq_one
  intro e _
  rw [Fintype.sum_bool, bernFactor_sum]

/-- Total probability of the product Bernoulli space equals `1`. -/
theorem bernProb_univ {m : ℕ} (p : Fin m → ℝ) :
    ∑ ω : Fin m → Bool, bernWeight p Finset.univ ω = 1 := by
  unfold bernWeight
  have h := Fintype.prod_sum (fun (e : Fin m) (b : Bool) => bernFactor (p e) b)
  rw [← h]
  apply Finset.prod_eq_one
  intro e _
  rw [Fintype.sum_bool, bernFactor_sum]

theorem bernProb_true {m : ℕ} (p : Fin m → ℝ) :
    bernProb (m := m) p (fun _ => True) = 1 := by
  simpa [bernProb] using bernProb_univ (m := m) p

theorem bernProb_false {m : ℕ} (p : Fin m → ℝ) :
    bernProb (m := m) p (fun _ => False) = 0 := by
  simp [bernProb]

theorem bernProb_not {m : ℕ} (p : Fin m → ℝ) (P : (Fin m → Bool) → Prop) :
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

theorem bernProb_nonneg {m : ℕ} {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin m → Bool) → Prop) : 0 ≤ bernProb p P := by
  classical
  unfold bernProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact bernWeight_nonneg hp0 hp1 Finset.univ ω
  · exact le_rfl

theorem bernProb_mono {m : ℕ} {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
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

theorem bernProb_le_one {m : ℕ} {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin m → Bool) → Prop) : bernProb p P ≤ 1 := by
  rw [← bernProb_true (m := m) p]
  exact bernProb_mono hp0 hp1 fun _ _ => trivial

theorem bernProb_union_le {m : ℕ} {p : Fin m → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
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

theorem bernProb_disjoint_or {m : ℕ} (p : Fin m → ℝ)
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
theorem bernProb_eq_sum_restricted {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m))
    (P : (Fin m → Bool) → Prop) (hP : DependsOn S P) :
    letI := Classical.decPred P
    bernProb p P =
      ∑ ω₁ : {e : Fin m // e ∈ S} → Bool,
        if P (fun e => if h : e ∈ S then ω₁ ⟨e, h⟩ else false)
        then ∏ e : {e : Fin m // e ∈ S}, bernFactor (p e) (ω₁ e)
        else 0 := by
  classical
  unfold bernProb bernWeight
  rw [Fintype.sum_equiv (splitEquiv S) _ (fun pair =>
      if P ((splitEquiv S).symm pair)
      then (∏ e : {e : Fin m // e ∈ S}, bernFactor (p e) (pair.1 e)) *
           (∏ e : {e : Fin m // e ∉ S}, bernFactor (p e) (pair.2 e))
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
          ∏ e : {e : Fin m // e ∉ S}, bernFactor (p e) (ω₂ e) = 1 := by
        rw [← Fintype.prod_sum (fun (e : {e : Fin m // e ∉ S}) (b : Bool) => bernFactor (p e) b)]
        apply Finset.prod_eq_one
        intro e _
        rw [Fintype.sum_bool, bernFactor_sum]
      rw [hsum2, mul_one]
    · simp [hcond]
  · intro ω
    have hleft : (splitEquiv S).symm (splitEquiv S ω) = ω := (splitEquiv S).left_inv ω
    rw [hleft, prod_univ_split S (fun e => bernFactor (p e) (ω e))]
    rfl

/-- **Exact independence of events supported on disjoint coordinate subsets.** -/
theorem bernProb_disjoint_and {m : ℕ} (p : Fin m → ℝ)
    {S₁ S₂ : Finset (Fin m)} (hd : Disjoint S₁ S₂)
    {P₁ P₂ : (Fin m → Bool) → Prop}
    (h1 : DependsOn S₁ P₁) (h2 : DependsOn S₂ P₂) :
    bernProb p (fun ω => P₁ ω ∧ P₂ ω) = bernProb p P₁ * bernProb p P₂ := by
  classical
  have h2' : DependsOn S₁ᶜ P₂ := h2.mono (Finset.subset_compl_iff_disjoint_left.mpr hd)
  unfold bernProb bernWeight
  rw [Fintype.sum_equiv (splitEquiv S₁) _ (fun pair =>
      (if P₁ (fun e => if h : e ∈ S₁ then pair.1 ⟨e, h⟩ else false)
       then ∏ e : {e : Fin m // e ∈ S₁}, bernFactor (p e) (pair.1 e) else 0) *
      (if P₂ (fun e => if h : e ∉ S₁ then pair.2 ⟨e, h⟩ else false)
       then ∏ e : {e : Fin m // e ∉ S₁}, bernFactor (p e) (pair.2 e) else 0))]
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
    rw [prod_univ_split S₁ (fun e => bernFactor (p e) (ω e))]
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

/-- Finite-product independence across pairwise disjoint coordinate subsets `S : ι → Finset (Fin m)`. -/
theorem bernProb_disjoint_forall {m : ℕ} {ι : Type*} [DecidableEq ι] (p : Fin m → ℝ)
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

/-- Probability that all coordinates in subset `S` are `false` equals the product of failure probabilities. -/
theorem bernProb_all_false_on {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    bernProb p (fun ω => ∀ e ∈ S, ω e = false) = ∏ e ∈ S, (1 - p e) := by
  have hdep : ∀ e ∈ S, DependsOn ({e} : Finset (Fin m)) (fun ω => ω e = false) := by
    intro e _ ω₁ ω₂ h
    dsimp only
    rw [h e (Finset.mem_singleton_self e)]
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint ({a} : Finset (Fin m)) {b} :=
    fun a _ b _ hab => Finset.disjoint_singleton.mpr hab
  rw [bernProb_disjoint_forall p S (fun e => {e}) hdisj (fun e ω => ω e = false) hdep]
  have hsingle : ∀ e ∈ S, bernProb p (fun ω => ω e = false) = 1 - p e := by
    intro e _
    rw [bernProb_eq_sum_restricted p {e} (fun ω => ω e = false) (hdep e (by assumption))]
    have huniv :
        (∑ ω₁ : {x : Fin m // x ∈ ({e} : Finset (Fin m))} → Bool,
          if (if h : e ∈ ({e} : Finset (Fin m)) then ω₁ ⟨e, h⟩ else false) = false
          then ∏ x : {x : Fin m // x ∈ ({e} : Finset (Fin m))}, bernFactor (p x) (ω₁ x)
          else 0) = 1 - p e := by
      let eqv : ({x : Fin m // x ∈ ({e} : Finset (Fin m))} → Bool) ≃ Bool :=
        { toFun := fun f => f ⟨e, Finset.mem_singleton_self e⟩
          invFun := fun b _ => b
          left_inv := fun f => by
            ext ⟨x, hx⟩
            have hxe : x = e := Finset.mem_singleton.mp hx
            subst hxe; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv eqv _ (fun b => if b = false then bernFactor (p e) b else 0)]
      · rw [Fintype.sum_bool]; simp [bernFactor]
      · intro f
        have hmem : e ∈ ({e} : Finset (Fin m)) := Finset.mem_singleton_self e
        simp only [eqv, Equiv.coe_fn_mk, hmem, dite_true]
        have hprod : ∏ x : {x : Fin m // x ∈ ({e} : Finset (Fin m))}, bernFactor (p x) (f x) =
            bernFactor (p e) (f ⟨e, hmem⟩) := by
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
  rw [Finset.prod_congr rfl hsingle]

/-- Probability of at least one `true` coordinate in `S` equals one minus the product of failure probabilities. -/
theorem bernProb_exists_true_on {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    bernProb p (fun ω => ∃ e ∈ S, ω e = true) = 1 - ∏ e ∈ S, (1 - p e) := by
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

/-- A fresh set of contacts offers one chance to extend an event. This identity
underlies both the exact two-hop update and the upper bound for longer paths. -/
theorem bernProb_fresh_union {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m))
    {E F : (Fin m → Bool) → Prop} (hE : DependsOn Bᶜ E) (hF : DependsOn Bᶜ F) :
    bernProb p (fun ω => E ω ∨ (F ω ∧ ∃ e ∈ B, ω e = true)) =
      bernProb p E + (1 - ∏ e ∈ B, (1 - p e)) * bernProb p (fun ω => ¬ E ω ∧ F ω) := by
  have hdep : DependsOn Bᶜ (fun ω => ¬ E ω ∧ F ω) :=
    fun x y h => and_congr (not_congr (hE x y h)) (hF x y h)
  have hb : DependsOn B (fun ω => ∃ e ∈ B, ω e = true) := by
    intro x y h
    constructor <;> rintro ⟨e, he, ht⟩
    · exact ⟨e, he, (h e he).symm.trans ht⟩
    · exact ⟨e, he, (h e he).trans ht⟩
  have hd : ∀ ω, ¬ (E ω ∧ ((¬ E ω ∧ F ω) ∧ ∃ e ∈ B, ω e = true)) :=
    fun _ h => h.2.1.1 h.1
  rw [mul_comm, ← bernProb_exists_true_on, ← bernProb_disjoint_and p disjoint_compl_left hdep hb,
      ← bernProb_disjoint_or p hd]
  exact bernProb_congr p fun ω => by by_cases h : E ω <;> simp [h]

end Curvature
