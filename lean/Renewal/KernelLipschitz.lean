import Mathlib

/-!
# Lipschitz contraction of conditional rewards

This module isolates the exact Kantorovich-to-Lipschitz implication used for
the ideal post-event kernel.  The data expose the two mathematical inputs:
the Kantorovich expectation inequality and contraction of the associated
Wasserstein cost.  Iteration then gives the future-reward estimate.
-/

namespace Renewal
namespace KernelLipschitz

/-- `f` has Lipschitz constant at most `L` for the (possibly problem-specific)
cost `distance`. -/
def LipschitzConstantAtMost {X : Type*} (distance : X → X → ℝ)
    (L : ℝ) (f : X → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ L * distance x y

/-- Abstract kernel action together with its Wasserstein comparison.  The
`kantorovich` field is the usual coupling/Kantorovich estimate, while
`contracts` is the ideal-kernel Wasserstein contraction theorem. -/
structure ContractingKernel (X : Type*) (distance : X → X → ℝ)
    (rate : ℝ) where
  act : (X → ℝ) → X → ℝ
  wasserstein : X → X → ℝ
  kantorovich : ∀ (f : X → ℝ) (L : ℝ), 0 ≤ L →
    LipschitzConstantAtMost distance L f →
    ∀ x y, |act f x - act f y| ≤ L * wasserstein x y
  contracts : ∀ x y, wasserstein x y ≤ rate * distance x y
  map_sub_const : ∀ (f : X → ℝ) (c : ℝ) (x : X),
    act (fun y ↦ f y - c) x = act f x - c

/-- Iterated action of an abstract kernel. -/
def ContractingKernel.power {X : Type*} {distance : X → X → ℝ}
    {rate : ℝ} (K : ContractingKernel X distance rate) :
    ℕ → (X → ℝ) → X → ℝ
  | 0, f => f
  | n + 1, f => K.act (K.power n f)

@[simp] theorem ContractingKernel.power_zero
    {X : Type*} {distance : X → X → ℝ} {rate : ℝ}
    (K : ContractingKernel X distance rate) (f : X → ℝ) :
    K.power 0 f = f := rfl

@[simp] theorem ContractingKernel.power_succ
    {X : Type*} {distance : X → X → ℝ} {rate : ℝ}
    (K : ContractingKernel X distance rate) (n : ℕ) (f : X → ℝ) :
    K.power (n + 1) f = K.act (K.power n f) := rfl

/-- Kantorovich duality and Wasserstein contraction propagate a Lipschitz
constant through one kernel step. -/
theorem act_lipschitz
    {X : Type*} {distance : X → X → ℝ} {rate L : ℝ}
    (K : ContractingKernel X distance rate)
    (hL : 0 ≤ L) (f : X → ℝ)
    (hf : LipschitzConstantAtMost distance L f) :
    LipschitzConstantAtMost distance (rate * L) (K.act f) := by
  intro x y
  calc
    |K.act f x - K.act f y| ≤ L * K.wasserstein x y :=
      K.kantorovich f L hL hf x y
    _ ≤ L * (rate * distance x y) :=
      mul_le_mul_of_nonneg_left (K.contracts x y) hL
    _ = (rate * L) * distance x y := by ring

/-- Iterating the ideal kernel multiplies the Lipschitz constant by the
corresponding power of its contraction rate. -/
theorem power_lipschitz
    {X : Type*} {distance : X → X → ℝ} {rate L : ℝ}
    (K : ContractingKernel X distance rate)
    (hrate : 0 ≤ rate) (hL : 0 ≤ L) (f : X → ℝ)
    (hf : LipschitzConstantAtMost distance L f) (n : ℕ) :
    LipschitzConstantAtMost distance (L * rate ^ n) (K.power n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      have hLn : 0 ≤ L * rate ^ n := mul_nonneg hL (pow_nonneg hrate n)
      have hstep := act_lipschitz K hLn (K.power n f) ih
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep

theorem sub_const_lipschitz
    {X : Type*} {distance : X → X → ℝ} {L c : ℝ}
    (f : X → ℝ) (hf : LipschitzConstantAtMost distance L f) :
    LipschitzConstantAtMost distance L (fun x ↦ f x - c) := by
  intro x y
  simpa only [sub_sub_sub_cancel_right] using hf x y

/-- Complete manuscript lemma: one-step contraction, the event-time reward
bound, and the centered future-reward bound at every positive lag. -/
theorem reward_lipschitz_contraction
    {X : Type*} {distance : X → X → ℝ} {rate Ctau mean : ℝ}
    (K : ContractingKernel X distance rate) (G : X → ℝ)
    (hrate0 : 0 ≤ rate) (_hrate1 : rate < 1) (hCtau : 0 ≤ Ctau)
    (hG : LipschitzConstantAtMost distance Ctau G) :
    (∀ (f : X → ℝ) (L : ℝ), 0 ≤ L →
      LipschitzConstantAtMost distance L f →
      LipschitzConstantAtMost distance (rate * L) (K.act f)) ∧
    LipschitzConstantAtMost distance Ctau G ∧
    ∀ ell : ℕ, 1 ≤ ell →
      LipschitzConstantAtMost distance (Ctau * rate ^ (ell - 1))
        (K.power (ell - 1) (fun x ↦ G x - mean)) := by
  refine ⟨?_, hG, ?_⟩
  · intro f L hL hf
    exact act_lipschitz K hL f hf
  · intro ell _hell
    exact power_lipschitz K hrate0 hCtau (fun x ↦ G x - mean)
      (sub_const_lipschitz G hG) (ell - 1)

end KernelLipschitz
end Renewal
