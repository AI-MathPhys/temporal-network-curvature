import Renewal.PhaseTarget
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Frozen directing phases

This file constructs the joint law of two conditionally independent interval
emissions from a common phase.  The covariance calculation is therefore a
kernel/Fubini theorem, rather than an assumed moment identity.
-/

open scoped ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Renewal
namespace FrozenPhase

noncomputable section

variable {Phase Law : Type*} [MeasurableSpace Phase] [MeasurableSpace Law]

/-- The directing law obtained by repeatedly applying a time-indexed update
to the phase-selected initial law. -/
def directingLaw
    (ν : Phase → Law) (update : Law → ℝ → Law)
    (waitingTime : Phase → ℕ → ℝ) (ξ : Phase) : ℕ → Law
  | 0 => ν ξ
  | n + 1 => update (directingLaw ν update waitingTime ξ n) (waitingTime ξ n)

omit [MeasurableSpace Phase] [MeasurableSpace Law] in
/-- A phasewise invariant law remains frozen through every directing update. -/
theorem directingLaw_eq_phase
    (ν : Phase → Law) (update : Law → ℝ → Law)
    (waitingTime : Phase → ℕ → ℝ)
    (hinvariant : ∀ ξ t, update (ν ξ) t = ν ξ) :
    ∀ ξ n, directingLaw ν update waitingTime ξ n = ν ξ := by
  intro ξ n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [directingLaw]
      rw [ih, hinvariant]

/-- Joint law of two emissions which, conditional on the phase, are
independent and have the same Markov-kernel law. -/
def phaseIIDPairLaw
    (phaseLaw : Measure Phase) (emission : Kernel Phase ℝ) :
    Measure (ℝ × ℝ) :=
  ((emission ×ₖ emission) ∘ₖ Kernel.const Unit phaseLaw) ()

instance phaseIIDPairLaw_isProbability
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission] :
    IsProbabilityMeasure (phaseIIDPairLaw phaseLaw emission) := by
  unfold phaseIIDPairLaw
  infer_instance

private theorem integral_phaseIIDPairLaw
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (phaseIIDPairLaw phaseLaw emission)) :
    ∫ pair, f pair ∂phaseIIDPairLaw phaseLaw emission =
      ∫ ξ, ∫ pair, f pair ∂(emission ξ).prod (emission ξ) ∂phaseLaw := by
  unfold phaseIIDPairLaw
  rw [Kernel.integral_comp hf]
  simp only [Kernel.const_apply, Kernel.prod_apply]

private theorem integral_fst_phaseIIDPairLaw
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (hfst : MemLp (fun pair : ℝ × ℝ => pair.1) 2
      (phaseIIDPairLaw phaseLaw emission)) :
    ∫ pair, pair.1 ∂phaseIIDPairLaw phaseLaw emission =
      ∫ ξ, ∫ x, x ∂emission ξ ∂phaseLaw := by
  have hfstInt := hfst.integrable (by norm_num)
  have hinner :
      ∀ᵐ ξ ∂phaseLaw,
        Integrable (fun pair : ℝ × ℝ => pair.1)
          ((emission ξ).prod (emission ξ)) := by
    have hcomp := hfstInt.ae_of_comp
    simpa only [phaseIIDPairLaw, Kernel.const_apply, Kernel.prod_apply] using hcomp
  rw [integral_phaseIIDPairLaw phaseLaw emission _ hfstInt]
  apply integral_congr_ae
  filter_upwards [hinner] with ξ hξ
  rw [MeasureTheory.integral_prod _ hξ]
  simp

private theorem integral_snd_phaseIIDPairLaw
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (hsnd : MemLp (fun pair : ℝ × ℝ => pair.2) 2
      (phaseIIDPairLaw phaseLaw emission)) :
    ∫ pair, pair.2 ∂phaseIIDPairLaw phaseLaw emission =
      ∫ ξ, ∫ x, x ∂emission ξ ∂phaseLaw := by
  have hsndInt := hsnd.integrable (by norm_num)
  have hinner :
      ∀ᵐ ξ ∂phaseLaw,
        Integrable (fun pair : ℝ × ℝ => pair.2)
          ((emission ξ).prod (emission ξ)) := by
    have hcomp := hsndInt.ae_of_comp
    simpa only [phaseIIDPairLaw, Kernel.const_apply, Kernel.prod_apply] using hcomp
  rw [integral_phaseIIDPairLaw phaseLaw emission _ hsndInt]
  apply integral_congr_ae
  filter_upwards [hinner] with ξ hξ
  rw [MeasureTheory.integral_prod _ hξ]
  simp

private theorem integral_mul_phaseIIDPairLaw
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (hfst : MemLp (fun pair : ℝ × ℝ => pair.1) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hsnd : MemLp (fun pair : ℝ × ℝ => pair.2) 2
      (phaseIIDPairLaw phaseLaw emission)) :
    ∫ pair, pair.1 * pair.2 ∂phaseIIDPairLaw phaseLaw emission =
      ∫ ξ, (∫ x, x ∂emission ξ) ^ 2 ∂phaseLaw := by
  have hmulInt :
      Integrable
        ((fun pair : ℝ × ℝ => pair.1) * fun pair : ℝ × ℝ => pair.2)
        (phaseIIDPairLaw phaseLaw emission) :=
    hfst.integrable_mul hsnd
  have hinner :
      ∀ᵐ ξ ∂phaseLaw,
        Integrable (fun pair : ℝ × ℝ => pair.1 * pair.2)
          ((emission ξ).prod (emission ξ)) := by
    have hcomp := hmulInt.ae_of_comp
    simpa only [phaseIIDPairLaw, Kernel.const_apply, Kernel.prod_apply,
      Pi.mul_apply] using hcomp
  have hrewrite :
      (∫ pair, pair.1 * pair.2 ∂phaseIIDPairLaw phaseLaw emission) =
        ∫ ξ, ∫ pair, pair.1 * pair.2
          ∂(emission ξ).prod (emission ξ) ∂phaseLaw := by
    simpa only [Pi.mul_apply] using
      integral_phaseIIDPairLaw phaseLaw emission
        ((fun pair : ℝ × ℝ => pair.1) * fun pair : ℝ × ℝ => pair.2) hmulInt
  rw [hrewrite]
  apply integral_congr_ae
  filter_upwards [hinner] with ξ hξ
  rw [MeasureTheory.integral_prod _ hξ]
  calc
    (∫ x, ∫ y, x * y ∂emission ξ ∂emission ξ) =
        ∫ x, x * (∫ y, y ∂emission ξ) ∂emission ξ := by
          congr 1
          funext x
          rw [integral_const_mul]
    _ = (∫ x, x ∂emission ξ) * (∫ y, y ∂emission ξ) := by
          rw [MeasureTheory.integral_mul_const]
    _ = (∫ x, x ∂emission ξ) ^ 2 := by ring

/-- Exact covariance of two conditionally iid emissions from a frozen phase:
it is the variance of the phase-dependent conditional mean. -/
theorem covariance_phaseIIDPairLaw
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (mean : Phase → ℝ)
    (hfst : MemLp (fun pair : ℝ × ℝ => pair.1) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hsnd : MemLp (fun pair : ℝ × ℝ => pair.2) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hmeanLp : MemLp mean 2 phaseLaw)
    (hmean : (fun ξ => ∫ x, x ∂emission ξ) =ᵐ[phaseLaw] mean) :
    cov[(fun pair : ℝ × ℝ => pair.1), (fun pair : ℝ × ℝ => pair.2);
        phaseIIDPairLaw phaseLaw emission] =
      Var[mean; phaseLaw] := by
  rw [covariance_eq_sub hfst hsnd, variance_eq_sub hmeanLp]
  rw [integral_fst_phaseIIDPairLaw phaseLaw emission hfst,
    integral_snd_phaseIIDPairLaw phaseLaw emission hsnd]
  have hmul := integral_mul_phaseIIDPairLaw phaseLaw emission hfst hsnd
  simp only [Pi.mul_apply] at hmul ⊢
  rw [hmul]
  rw [integral_congr_ae hmean]
  have hsq : (fun ξ => (∫ x, x ∂emission ξ) ^ 2) =ᵐ[phaseLaw]
      fun ξ => mean ξ ^ 2 := hmean.fun_comp fun x => x ^ 2
  rw [integral_congr_ae hsq]
  simp only [Pi.pow_apply, pow_two]

/-- Under square integrability, frozen-phase covariance is strictly positive
exactly when the conditional mean is not almost surely constant. -/
theorem covariance_phaseIIDPairLaw_pos_iff
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (mean : Phase → ℝ)
    (hfst : MemLp (fun pair : ℝ × ℝ => pair.1) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hsnd : MemLp (fun pair : ℝ × ℝ => pair.2) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hmeanLp : MemLp mean 2 phaseLaw)
    (hmean : (fun ξ => ∫ x, x ∂emission ξ) =ᵐ[phaseLaw] mean) :
    0 < cov[(fun pair : ℝ × ℝ => pair.1), (fun pair : ℝ × ℝ => pair.2);
        phaseIIDPairLaw phaseLaw emission] ↔
      ¬ mean =ᵐ[phaseLaw] fun _ => ∫ ξ, mean ξ ∂phaseLaw := by
  rw [covariance_phaseIIDPairLaw phaseLaw emission mean hfst hsnd hmeanLp hmean]
  constructor
  · intro hpos hconst
    have hz : Var[mean; phaseLaw] = 0 := by
      rw [variance_congr hconst]
      rw [variance_eq_integral measurable_const.aemeasurable]
      simp
    linarith
  · intro hnonconst
    have hnonneg := variance_nonneg mean phaseLaw
    apply lt_of_le_of_ne hnonneg
    intro hz
    apply hnonconst
    exact ae_eq_integral_of_variance_eq_zero hmeanLp hz.symm

omit [MeasurableSpace Law] in
/-- Statement-shaped frozen-phase theorem.  The pair law is the law of the
two emissions at any two distinct event indices: conditional on the common
phase it is the product of the same emission kernel.  Thus every positive lag
has the same covariance, equal to the variance of the phase-dependent mean.
-/
theorem frozen_phase_memory
    (phaseLaw : Measure Phase) [IsProbabilityMeasure phaseLaw]
    (ν : Phase → Law) (update : Law → ℝ → Law)
    (waitingTime : Phase → ℕ → ℝ)
    (hinvariant : ∀ ξ t, update (ν ξ) t = ν ξ)
    (emission : Kernel Phase ℝ) [IsMarkovKernel emission]
    (mean : Phase → ℝ)
    (hfst : MemLp (fun pair : ℝ × ℝ => pair.1) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hsnd : MemLp (fun pair : ℝ × ℝ => pair.2) 2
      (phaseIIDPairLaw phaseLaw emission))
    (hmeanLp : MemLp mean 2 phaseLaw)
    (hmean : (fun ξ => ∫ x, x ∂emission ξ) =ᵐ[phaseLaw] mean) :
    (∀ ξ n, directingLaw ν update waitingTime ξ n = ν ξ) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        cov[(fun pair : ℝ × ℝ => pair.1), (fun pair : ℝ × ℝ => pair.2);
            phaseIIDPairLaw phaseLaw emission] =
          Var[mean; phaseLaw]) ∧
      (0 < cov[(fun pair : ℝ × ℝ => pair.1),
          (fun pair : ℝ × ℝ => pair.2);
          phaseIIDPairLaw phaseLaw emission] ↔
        ¬ mean =ᵐ[phaseLaw] fun _ => ∫ ξ, mean ξ ∂phaseLaw) := by
  refine ⟨directingLaw_eq_phase ν update waitingTime hinvariant, ?_, ?_⟩
  · intro _ℓ _hℓ
    exact covariance_phaseIIDPairLaw phaseLaw emission mean
      hfst hsnd hmeanLp hmean
  · exact covariance_phaseIIDPairLaw_pos_iff phaseLaw emission mean
      hfst hsnd hmeanLp hmean

end

end FrozenPhase
end Renewal
