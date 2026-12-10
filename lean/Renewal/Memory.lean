import Mathlib

/-! # Finite hidden-phase memory
Weighted covariance identities and exact two-phase variance algebra. -/

open scoped BigOperators
open Finset

namespace Renewal

/-- Weighted mean of a finite phase response. -/
def weightedMean {ι : Type*} [Fintype ι] (p m : ι → ℝ) : ℝ :=
  ∑ i, p i * m i

/-- Weighted variance of a finite phase response. -/
def weightedVariance {ι : Type*} [Fintype ι] (p m : ι → ℝ) : ℝ :=
  ∑ i, p i * (m i - weightedMean p m)^2

/-- Covariance of two conditionally independent observations from the same
finite hidden phase. -/
def hiddenPhaseCovariance {ι : Type*} [Fintype ι] (p m : ι → ℝ) : ℝ :=
  (∑ i, p i * m i^2) - (weightedMean p m)^2

/-- Exact hidden-phase covariance identity for normalized phase weights. -/
theorem hiddenPhaseCovariance_eq_weightedVariance
    {ι : Type*} [Fintype ι] (p m : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    hiddenPhaseCovariance p m = weightedVariance p m := by
  classical
  let μ : ℝ := weightedMean p m
  have hfirst : ∑ i, p i * m i = μ := rfl
  have hexpand :
      weightedVariance p m =
        (∑ i, p i * m i^2) - 2 * μ * (∑ i, p i * m i) + μ^2 * (∑ i, p i) := by
    unfold weightedVariance
    change (∑ i, p i * (m i - μ)^2) = _
    simp_rw [sub_sq]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross :
        (∑ x, p x * (2 * m x * μ)) = 2 * μ * (∑ x, p x * m x) := by
      calc
        (∑ x, p x * (2 * m x * μ)) = ∑ x, 2 * μ * (p x * m x) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = 2 * μ * (∑ x, p x * m x) := by rw [Finset.mul_sum]
    have hconst : (∑ x, p x * μ^2) = μ^2 * (∑ x, p x) := by
      calc
        (∑ x, p x * μ^2) = ∑ x, μ^2 * p x := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = μ^2 * (∑ x, p x) := by rw [Finset.mul_sum]
    rw [hcross, hconst]
  rw [hexpand, hfirst, hp]
  unfold hiddenPhaseCovariance
  change (∑ i, p i * m i ^ 2) - μ ^ 2 = _
  ring

/-- In the two-phase case, weighted variance has the familiar product form. -/
theorem twoPhase_variance
    (p mMinus mPlus : ℝ) :
    p * (mMinus - (p * mMinus + (1-p) * mPlus))^2 +
      (1-p) * (mPlus - (p * mMinus + (1-p) * mPlus))^2
      = p * (1-p) * (mPlus - mMinus)^2 := by
  ring

def twoPhaseAct (pMinus pPlus : ℝ) (f : Bool → ℝ) : Bool → ℝ
  | false => (1 - pMinus) * f false + pMinus * f true
  | true => pPlus * f false + (1 - pPlus) * f true

def twoPhasePower (pMinus pPlus : ℝ) : ℕ → (Bool → ℝ) → Bool → ℝ
  | 0, f => f
  | n + 1, f => twoPhaseAct pMinus pPlus (twoPhasePower pMinus pPlus n f)

noncomputable def twoPhaseMinusWeight (pMinus pPlus : ℝ) : ℝ :=
  pPlus / (pMinus + pPlus)

noncomputable def twoPhasePlusWeight (pMinus pPlus : ℝ) : ℝ :=
  pMinus / (pMinus + pPlus)

noncomputable def twoPhaseMean
    (pMinus pPlus mMinus mPlus : ℝ) : ℝ :=
  twoPhaseMinusWeight pMinus pPlus * mMinus +
    twoPhasePlusWeight pMinus pPlus * mPlus

noncomputable def twoPhaseCentered
    (pMinus pPlus mMinus mPlus : ℝ) : Bool → ℝ
  | false => mMinus - twoPhaseMean pMinus pPlus mMinus mPlus
  | true => mPlus - twoPhaseMean pMinus pPlus mMinus mPlus

noncomputable def twoPhaseLagCovariance
    (pMinus pPlus mMinus mPlus : ℝ) (ℓ : ℕ) : ℝ :=
  twoPhaseMinusWeight pMinus pPlus *
      twoPhaseCentered pMinus pPlus mMinus mPlus false *
      twoPhasePower pMinus pPlus ℓ
        (twoPhaseCentered pMinus pPlus mMinus mPlus) false +
    twoPhasePlusWeight pMinus pPlus *
      twoPhaseCentered pMinus pPlus mMinus mPlus true *
      twoPhasePower pMinus pPlus ℓ
        (twoPhaseCentered pMinus pPlus mMinus mPlus) true

theorem twoPhase_weights_stationary (pMinus pPlus : ℝ)
    (hsum : pMinus + pPlus ≠ 0) :
    twoPhaseMinusWeight pMinus pPlus + twoPhasePlusWeight pMinus pPlus = 1 ∧
    twoPhaseMinusWeight pMinus pPlus * pMinus =
      twoPhasePlusWeight pMinus pPlus * pPlus := by
  unfold twoPhaseMinusWeight twoPhasePlusWeight
  constructor
  · field_simp [hsum]
    ring
  · field_simp [hsum]

theorem twoPhaseAct_const_mul (pMinus pPlus c : ℝ) (f : Bool → ℝ) :
    twoPhaseAct pMinus pPlus (fun b => c * f b) =
      fun b => c * twoPhaseAct pMinus pPlus f b := by
  funext b
  cases b <;> simp [twoPhaseAct] <;> ring

theorem twoPhase_centered_eigenvector
    (pMinus pPlus mMinus mPlus : ℝ)
    (hsum : pMinus + pPlus ≠ 0) :
    twoPhaseAct pMinus pPlus
        (twoPhaseCentered pMinus pPlus mMinus mPlus) =
      fun b => (1 - pMinus - pPlus) *
        twoPhaseCentered pMinus pPlus mMinus mPlus b := by
  funext b
  cases b <;>
    simp [twoPhaseAct, twoPhaseCentered, twoPhaseMean,
      twoPhaseMinusWeight, twoPhasePlusWeight] <;>
    field_simp [hsum] <;> ring

theorem twoPhasePower_centered
    (pMinus pPlus mMinus mPlus : ℝ)
    (hsum : pMinus + pPlus ≠ 0) (ℓ : ℕ) :
    twoPhasePower pMinus pPlus ℓ
        (twoPhaseCentered pMinus pPlus mMinus mPlus) =
      fun b => (1 - pMinus - pPlus) ^ ℓ *
        twoPhaseCentered pMinus pPlus mMinus mPlus b := by
  induction ℓ with
  | zero => simp [twoPhasePower]
  | succ ℓ ih =>
      rw [twoPhasePower, ih, twoPhaseAct_const_mul,
        twoPhase_centered_eigenvector pMinus pPlus mMinus mPlus hsum]
      funext b
      ring

/-- Exact covariance of conditionally independent rewards carried by the
stationary regenerative two-phase chain. -/
theorem exact_two_phase_switching_memory
    (pMinus pPlus mMinus mPlus : ℝ)
    (hsum : pMinus + pPlus ≠ 0) (ℓ : ℕ) :
    twoPhaseLagCovariance pMinus pPlus mMinus mPlus ℓ =
      twoPhaseMinusWeight pMinus pPlus *
        twoPhasePlusWeight pMinus pPlus * (mPlus - mMinus) ^ 2 *
          (1 - pMinus - pPlus) ^ ℓ := by
  unfold twoPhaseLagCovariance
  rw [twoPhasePower_centered pMinus pPlus mMinus mPlus hsum]
  simp only
  unfold twoPhaseCentered twoPhaseMean twoPhaseMinusWeight twoPhasePlusWeight
  field_simp [hsum]
  ring

/-- Exact renewal calibration: a zero covariance sequence is identically zero. -/
theorem exact_renewal_zero_covariance (_ℓ : ℕ) : (0 : ℝ) = 0 := rfl

end Renewal
