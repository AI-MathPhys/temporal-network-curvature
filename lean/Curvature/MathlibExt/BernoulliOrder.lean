import Curvature.MathlibExt.ProductBernoulli

/-!
# Stochastic order of finite product measures

Changing one success probability affects an increasing event only when
that coordinate is pivotal. The comparison is for the actual finite
Bernoulli laws used in the recurrences and needs no auxiliary measure.
-/

namespace Curvature
open Finset

variable {m : ℕ} {p q : Fin m → ℝ} {A : (Fin m → Bool) → Prop}

/-- Marginal probabilities use only the rates in the support of the event. -/
theorem DependsOn.prob_congr {S : Finset (Fin m)} (hA : DependsOn S A)
    (h : ∀ e ∈ S, p e = q e) : bernProb p A = bernProb q A := by
  classical
  rw [bernProb_eq_sum_restricted p S A hA, bernProb_eq_sum_restricted q S A hA]
  exact sum_congr rfl fun ω _ => if_congr Iff.rfl
    (prod_congr rfl fun e _ => by rw [h e e.property]) rfl

/-- Varying one rate increases the probability of every increasing event.
The coefficient of that rate is the probability of a pivotal configuration. -/
theorem bernProb_mono_one (hp : 0 ≤ p) (hp' : p ≤ 1)
    (e : Fin m) (he : p e ≤ q e) (hoff : ∀ j, j ≠ e → p j = q j)
    (inc : ∀ x y : Fin m → Bool, (∀ j, x j = true → y j = true) → A x → A y) :
    bernProb p A ≤ bernProb q A := by
  let B (b : Bool) (ω : Fin m → Bool) := A (Function.update ω e b)
  have dep (b) : DependsOn ({e}ᶜ : Finset (Fin m)) (B b) := by
    intro x y h
    have eq : Function.update x e b = Function.update y e b := by
      ext j
      by_cases hj : j = e
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j (by simp [hj])
    unfold B
    rw [eq]
  let pivotal := fun ω => ¬ B false ω ∧ B true ω
  have d : DependsOn ({e}ᶜ : Finset (Fin m)) pivotal :=
    fun x y h => and_congr (not_congr (dep false x y h)) (dep true x y h)
  have repr (r : Fin m → ℝ) :
      bernProb r A = bernProb r (B false) + r e * bernProb r pivotal := by
    have step := bernProb_fresh_union r {e} (dep false) (dep true)
    simp only [prod_singleton, sub_sub_cancel] at step
    refine Eq.trans (bernProb_congr r ?_) step
    intro ω
    simp only [B, mem_singleton, exists_eq_left]
    have same : Function.update ω e (ω e) = ω := Function.update_eq_self e ω
    have sub : A (Function.update ω e false) → A ω := by
      apply inc
      intro j
      by_cases hj : j = e
      · subst j; simp
      · rw [Function.update_of_ne hj]; exact id
    cases hw : ω e <;> rw [hw] at same <;> simp [same]
    exact sub
  have off : ∀ j ∈ ({e}ᶜ : Finset (Fin m)), p j = q j :=
    fun j hj => hoff j (by simpa using hj)
  rw [repr p, repr q, ← (dep false).prob_congr off, ← d.prob_congr off]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (bernProb_nonneg hp hp' _))

/-- Stochastic dominance under componentwise increases, including the endpoints 0 and 1. -/
theorem bernProb_mono_rates (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (inc : ∀ x y : Fin m → Bool, (∀ j, x j = true → y j = true) → A x → A y) :
    bernProb p A ≤ bernProb q A := by
  let mix (S : Finset (Fin m)) (j : Fin m) := if j ∈ S then q j else p j
  have step (S : Finset (Fin m)) : bernProb p A ≤ bernProb (mix S) A := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert e S he ih =>
      have low : p ≤ mix S := fun j => by unfold mix; split <;> first | exact hpq j | exact le_rfl
      have high : mix S ≤ q := fun j => by unfold mix; split <;> first | exact hpq j | exact le_rfl
      refine ih.trans (bernProb_mono_one (hp.trans low) (high.trans hq) e ?_ ?_ inc)
      · simpa [mix, he] using hpq e
      · intro j hj
        simp [mix, hj]
  simpa [mix] using step univ

end Curvature
