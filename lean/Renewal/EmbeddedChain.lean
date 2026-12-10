import Mathlib

/-! # Finite stationary embedded reward chains

This module proves the finite-state algebra underlying the residual-memory
operator formula.  The transition law and transition reward are explicit;
no analytic interface is imported.
-/

open scoped BigOperators
open Finset

namespace Renewal
namespace EmbeddedChain

variable {State : Type*} [Fintype State]

/-- A finite Markov kernel, represented by its transition weights. -/
structure Kernel (State : Type*) [Fintype State] where
  weight : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  row_sum : ∀ x, ∑ y, weight x y = 1

/-- Action of a finite kernel on a real observable. -/
def Kernel.act (K : Kernel State) (f : State → ℝ) (x : State) : ℝ :=
  ∑ y, K.weight x y * f y

theorem Kernel.act_sub_const (K : Kernel State) (f : State → ℝ) (c : ℝ)
    (x : State) :
    K.act (fun y => f y - c) x = K.act f x - c := by
  unfold Kernel.act
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, K.row_sum x]
  ring

theorem Kernel.act_add (K : Kernel State) (f g : State → ℝ) :
    K.act (f + g) = K.act f + K.act g := by
  funext x
  unfold Kernel.act
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem Kernel.act_smul (K : Kernel State) (c : ℝ) (f : State -> ℝ) :
    K.act (c • f) = c • K.act f := by
  funext x
  unfold Kernel.act
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Iterated action of a finite kernel. -/
def Kernel.power (K : Kernel State) : ℕ → (State → ℝ) → State → ℝ
  | 0, f => f
  | n + 1, f => K.act (K.power n f)

@[simp] theorem Kernel.power_zero (K : Kernel State) (f : State → ℝ) :
    K.power 0 f = f := rfl

@[simp] theorem Kernel.power_succ (K : Kernel State) (n : ℕ) (f : State → ℝ) :
    K.power (n + 1) f = K.act (K.power n f) := rfl

theorem Kernel.power_add (K : Kernel State) (n : ℕ) (f g : State → ℝ) :
    K.power n (f + g) = K.power n f + K.power n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Kernel.power_succ, ih, Kernel.act_add]

/-- A probability weight invariant under `K`. -/
structure StationaryLaw (K : Kernel State) where
  weight : State → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
  invariant : ∀ y, ∑ x, weight x * K.weight x y = weight y

/-- Expectation under a finite stationary law. -/
def StationaryLaw.expect {K : Kernel State} (π : StationaryLaw K)
    (f : State → ℝ) : ℝ := ∑ x, π.weight x * f x

/-- A real reward attached to each transition of a stationary chain. -/
structure RewardChain (State : Type*) [Fintype State] where
  kernel : Kernel State
  stationary : StationaryLaw kernel
  reward : State → State → ℝ

namespace RewardChain

variable (C : RewardChain State)

/-- Conditional mean of the next transition reward. -/
def meanReward (x : State) : ℝ :=
  ∑ y, C.kernel.weight x y * C.reward x y

/-- Stationary mean transition reward. -/
def stationaryMean : ℝ := C.stationary.expect C.meanReward

/-- Centered conditional mean reward. -/
def centeredMean (x : State) : ℝ := C.meanReward x - C.stationaryMean

/-- Centered transition-reward operator from the manuscript. -/
def rewardOperator (f : State → ℝ) (x : State) : ℝ :=
  ∑ y, C.kernel.weight x y * (C.reward x y - C.stationaryMean) * f y

/-- The finite stationary covariance at lag `ell + 1`, after the Markov
property has integrated out the intervening states.  This is also the direct
finite-dimensional joint-expectation formula. -/
def lagCovariance (ell : ℕ) : ℝ :=
  ∑ x, C.stationary.weight x *
    ∑ y, C.kernel.weight x y * (C.reward x y - C.stationaryMean) *
      C.kernel.power ell C.centeredMean y

/-- Conditional mean of the transition reward occurring after `n` further
kernel steps.  This recursion is independent of the covariance-operator
formula and represents the finite Markov trajectory calculation. -/
def expectedRewardAfter : ℕ → State → ℝ
  | 0 => C.meanReward
  | n + 1 => C.kernel.act (expectedRewardAfter n)

/-- Covariance obtained from the finite stationary two-reward joint law:
first sample `x` from `π`, then the first transition `x → y`, and use the
Markov recursion for the reward `ell` transitions later. -/
def trajectoryLagCovariance (ell : ℕ) : ℝ :=
  ∑ x, C.stationary.weight x *
    ∑ y, C.kernel.weight x y * (C.reward x y - C.stationaryMean) *
      (C.expectedRewardAfter ell y - C.stationaryMean)

theorem expectedRewardAfter_eq_power (n : ℕ) :
    C.expectedRewardAfter n = C.kernel.power n C.meanReward := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expectedRewardAfter, Kernel.power_succ]
      rw [ih]

theorem Kernel.power_smul (K : Kernel State) (n : ℕ) (c : ℝ)
    (f : State -> ℝ) :
    K.power n (c • f) = c • K.power n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Kernel.power_succ, ih, Kernel.act_smul]
      rfl

theorem kernel_power_centeredMean (n : ℕ) :
    C.kernel.power n C.centeredMean =
      fun x => C.expectedRewardAfter n x - C.stationaryMean := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      rw [Kernel.power_succ, ih, Kernel.act_sub_const]
      rfl

/-- The centered conditional reward has stationary mean zero. -/
theorem expect_centeredMean_eq_zero :
    C.stationary.expect C.centeredMean = 0 := by
  simp only [StationaryLaw.expect, centeredMean, stationaryMean]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, C.stationary.total]
  ring

/-- Exact finite-state residual-memory operator identity. -/
theorem lagCovariance_eq_rewardOperator (ell : ℕ) :
    C.lagCovariance ell =
      C.stationary.expect
        (C.rewardOperator (C.kernel.power ell C.centeredMean)) := by
  rfl

/-- The independently defined finite trajectory covariance equals the direct
finite-dimensional covariance formula. -/
theorem trajectoryLagCovariance_eq_lagCovariance (ell : ℕ) :
    C.trajectoryLagCovariance ell = C.lagCovariance ell := by
  unfold trajectoryLagCovariance lagCovariance
  rw [C.kernel_power_centeredMean ell]

/-- Manuscript indexing: for every `ℓ ≥ 1`, the covariance between the first
and `(ℓ+1)`-st rewards is `π (R (K^(ℓ-1) Ḡ))`. -/
theorem memory_operator_formula (ell : ℕ) (_hEll : 1 ≤ ell) :
    C.lagCovariance (ell - 1) =
      C.stationary.expect
        (C.rewardOperator (C.kernel.power (ell - 1) C.centeredMean)) := by
  exact C.lagCovariance_eq_rewardOperator (ell - 1)

/-- Exact residual-memory operator formula starting from the independent
finite Markov trajectory covariance. -/
theorem trajectory_memory_operator_formula (ell : ℕ) (_hEll : 1 ≤ ell) :
    C.trajectoryLagCovariance (ell - 1) =
      C.stationary.expect
        (C.rewardOperator (C.kernel.power (ell - 1) C.centeredMean)) := by
  rw [C.trajectoryLagCovariance_eq_lagCovariance]
  exact C.memory_operator_formula ell _hEll

/-- The lag-one specialization. -/
theorem lagOne_covariance :
    C.lagCovariance 0 = C.stationary.expect (C.rewardOperator C.centeredMean) := by
  simpa using C.lagCovariance_eq_rewardOperator 0

def weightedInner (f g : State → ℝ) : ℝ :=
  ∑ y, C.stationary.weight y * f y * g y

theorem weightedInner_add_left (f g h : State → ℝ) :
    C.weightedInner (f + g) h = C.weightedInner f h + C.weightedInner g h := by
  unfold weightedInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Pi.add_apply]
  ring

theorem weightedInner_add_right (f g h : State → ℝ) :
    C.weightedInner f (g + h) = C.weightedInner f g + C.weightedInner f h := by
  unfold weightedInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Pi.add_apply]
  ring

theorem weightedInner_smul_right (f g : State -> ℝ) (c : ℝ) :
    C.weightedInner f (c • g) = c * C.weightedInner f g := by
  unfold weightedInner
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

def weightedL2Sq (f : State → ℝ) : ℝ :=
  ∑ y, C.stationary.weight y * (f y) ^ 2

noncomputable def weightedL2Norm (f : State → ℝ) : ℝ :=
  Real.sqrt (C.weightedL2Sq f)

/-- Detailed balance for the stationary kernel. -/
def IsReversible : Prop :=
  ∀ x y, C.stationary.weight x * C.kernel.weight x y =
    C.stationary.weight y * C.kernel.weight y x

/-- Absolute spectral-gap estimate on the centered finite weighted `L²`
space.  For a reversible kernel this is the standard bound on the absolute
value of every nonconstant eigenvalue. -/
def HasAbsoluteSpectralGap (κ : ℝ) : Prop :=
  ∀ f, C.stationary.expect f = 0 →
    C.weightedL2Sq (C.kernel.act f) ≤ κ ^ 2 * C.weightedL2Sq f

theorem weightedL2Sq_nonneg (f : State → ℝ) :
    0 ≤ C.weightedL2Sq f := by
  unfold weightedL2Sq
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.stationary.nonneg y) (sq_nonneg (f y))

theorem reversible_self_adjoint (hrev : C.IsReversible) (f g : State → ℝ) :
    C.weightedInner f (C.kernel.act g) =
      C.weightedInner (C.kernel.act f) g := by
  classical
  unfold weightedInner Kernel.act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  calc
    C.stationary.weight x * f x * (C.kernel.weight x y * g y) =
        (C.stationary.weight x * C.kernel.weight x y) * f x * g y := by ring
    _ = (C.stationary.weight y * C.kernel.weight y x) * f x * g y := by
      rw [hrev x y]
    _ = C.stationary.weight y * (C.kernel.weight y x * f x) * g y := by ring

theorem abs_weightedInner_le (f g : State → ℝ) :
    |C.weightedInner f g| ≤ C.weightedL2Norm f * C.weightedL2Norm g := by
  unfold weightedInner weightedL2Norm weightedL2Sq
  calc
    |∑ y, C.stationary.weight y * f y * g y| ≤
        ∑ y, |C.stationary.weight y * f y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, (Real.sqrt (C.stationary.weight y) * |f y|) *
        (Real.sqrt (C.stationary.weight y) * |g y|) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_mul, abs_of_nonneg (C.stationary.nonneg y)]
      have hs := Real.sq_sqrt (C.stationary.nonneg y)
      calc
        C.stationary.weight y * |f y| * |g y| =
            Real.sqrt (C.stationary.weight y) ^ 2 * |f y| * |g y| := by rw [hs]
        _ = (Real.sqrt (C.stationary.weight y) * |f y|) *
            (Real.sqrt (C.stationary.weight y) * |g y|) := by ring
    _ ≤ Real.sqrt (∑ y, (Real.sqrt (C.stationary.weight y) * |f y|) ^ 2) *
        Real.sqrt (∑ y, (Real.sqrt (C.stationary.weight y) * |g y|) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Real.sqrt (∑ y, C.stationary.weight y * f y ^ 2) *
        Real.sqrt (∑ y, C.stationary.weight y * g y ^ 2) := by
      congr 2 <;>
        apply Finset.sum_congr rfl <;>
        intro y _ <;>
        rw [mul_pow, Real.sq_sqrt (C.stationary.nonneg y), sq_abs]

theorem weightedL2Norm_nonneg (f : State → ℝ) :
    0 ≤ C.weightedL2Norm f := Real.sqrt_nonneg _

theorem stationary_expect_kernel_act (f : State → ℝ) :
    C.stationary.expect (C.kernel.act f) = C.stationary.expect f := by
  classical
  unfold StationaryLaw.expect Kernel.act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    ∑ x, C.stationary.weight x * (C.kernel.weight x y * f y) =
        ∑ x, (C.stationary.weight x * C.kernel.weight x y) * f y := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ x, C.stationary.weight x * C.kernel.weight x y) * f y := by
      rw [Finset.sum_mul]
    _ = C.stationary.weight y * f y := by rw [C.stationary.invariant y]

theorem kernel_act_weightedL2Sq_le (f : State → ℝ) :
    C.weightedL2Sq (C.kernel.act f) ≤ C.weightedL2Sq f := by
  classical
  have hrow (x : State) :
      (C.kernel.act f x) ^ 2 ≤
        ∑ y, C.kernel.weight x y * (f y) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => Real.sqrt (C.kernel.weight x y))
      (fun y => Real.sqrt (C.kernel.weight x y) * f y)
    calc
      (C.kernel.act f x) ^ 2 =
          (∑ y, Real.sqrt (C.kernel.weight x y) *
            (Real.sqrt (C.kernel.weight x y) * f y)) ^ 2 := by
              congr 1
              unfold Kernel.act
              apply Finset.sum_congr rfl
              intro y _
              rw [← mul_assoc, Real.mul_self_sqrt (C.kernel.nonneg x y)]
      _ ≤ (∑ y, (Real.sqrt (C.kernel.weight x y)) ^ 2) *
          ∑ y, (Real.sqrt (C.kernel.weight x y) * f y) ^ 2 := hcs
      _ = ∑ y, C.kernel.weight x y * (f y) ^ 2 := by
            simp_rw [mul_pow]
            rw [show (∑ y, Real.sqrt (C.kernel.weight x y) ^ 2) = 1 by
              calc
                _ = ∑ y, C.kernel.weight x y := by
                  apply Finset.sum_congr rfl
                  intro y _
                  rw [Real.sq_sqrt (C.kernel.nonneg x y)]
                _ = 1 := C.kernel.row_sum x]
            simp only [one_mul]
            apply Finset.sum_congr rfl
            intro y _
            rw [Real.sq_sqrt (C.kernel.nonneg x y)]
  unfold weightedL2Sq
  calc
    ∑ x, C.stationary.weight x * (C.kernel.act f x) ^ 2 ≤
        ∑ x, C.stationary.weight x *
          (∑ y, C.kernel.weight x y * (f y) ^ 2) := by
            apply Finset.sum_le_sum
            intro x _
            exact mul_le_mul_of_nonneg_left (hrow x) (C.stationary.nonneg x)
    _ = C.stationary.expect (C.kernel.act fun y => (f y) ^ 2) := by rfl
    _ = C.stationary.expect (fun y => (f y) ^ 2) :=
          C.stationary_expect_kernel_act _
    _ = ∑ y, C.stationary.weight y * (f y) ^ 2 := rfl

theorem absoluteSpectralGap_contract
    (κ : ℝ) (hκ : 0 ≤ κ) (hgap : C.HasAbsoluteSpectralGap κ)
    (f : State → ℝ) (hf : C.stationary.expect f = 0) :
    C.weightedL2Norm (C.kernel.act f) ≤ κ * C.weightedL2Norm f := by
  have hsq := hgap f hf
  have hleft := Real.sq_sqrt (C.weightedL2Sq_nonneg (C.kernel.act f))
  have hright := Real.sq_sqrt (C.weightedL2Sq_nonneg f)
  have hnleft := C.weightedL2Norm_nonneg (C.kernel.act f)
  have hnright := C.weightedL2Norm_nonneg f
  unfold weightedL2Norm at hleft hright hnleft hnright ⊢
  rw [← hleft, ← hright] at hsq
  apply (sq_le_sq₀ hnleft (mul_nonneg hκ hnright)).mp
  simpa [mul_pow] using hsq

theorem expect_power_centered_eq_zero (n : ℕ) :
    C.stationary.expect (C.kernel.power n C.centeredMean) = 0 := by
  induction n with
  | zero => simpa using C.expect_centeredMean_eq_zero
  | succ n ih =>
      rw [Kernel.power_succ, C.stationary_expect_kernel_act, ih]

theorem norm_power_centered_le
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hcontract : ∀ f, C.stationary.expect f = 0 →
      C.weightedL2Norm (C.kernel.act f) ≤ κ * C.weightedL2Norm f)
    (n : ℕ) :
    C.weightedL2Norm (C.kernel.power n C.centeredMean) ≤
      κ ^ n * C.weightedL2Norm C.centeredMean := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Kernel.power_succ]
      calc
        C.weightedL2Norm (C.kernel.act (C.kernel.power n C.centeredMean)) ≤
            κ * C.weightedL2Norm (C.kernel.power n C.centeredMean) :=
          hcontract _ (C.expect_power_centered_eq_zero n)
        _ ≤ κ * (κ ^ n * C.weightedL2Norm C.centeredMean) :=
          mul_le_mul_of_nonneg_left ih hκ
        _ = κ ^ (n + 1) * C.weightedL2Norm C.centeredMean := by ring

noncomputable def backwardReward (y : State) : ℝ :=
  (∑ x, C.stationary.weight x * C.kernel.weight x y *
      (C.reward x y - C.stationaryMean)) / C.stationary.weight y

theorem expect_rewardOperator_eq_weightedInner_backward
    (hπ : ∀ y, 0 < C.stationary.weight y) (f : State → ℝ) :
    C.stationary.expect (C.rewardOperator f) =
      C.weightedInner C.backwardReward f := by
  classical
  unfold StationaryLaw.expect rewardOperator weightedInner backwardReward
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hπ0 : C.stationary.weight y ≠ 0 := ne_of_gt (hπ y)
  field_simp [hπ0]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Finite-state two-sided covariance identity and the explicit Riesz
representative of the transition-reward functional. -/
theorem two_sided_memory_formula
    (hπ : ∀ y, 0 < C.stationary.weight y) (ell : ℕ) (_hEll : 1 ≤ ell) :
    C.trajectoryLagCovariance (ell - 1) =
        C.weightedInner C.backwardReward
          (C.kernel.power (ell - 1) C.centeredMean) ∧
      (∀ f, C.stationary.expect (C.rewardOperator f) =
        C.weightedInner C.backwardReward f) := by
  constructor
  · rw [C.trajectory_memory_operator_formula ell _hEll]
    exact C.expect_rewardOperator_eq_weightedInner_backward hπ _
  · exact C.expect_rewardOperator_eq_weightedInner_backward hπ

/-- Finite spectral-gap decay of residual memory.  The two moment bounds are
the finite conditional-variance inequalities for the backward and forward
reward projections. -/
theorem spectral_gap_memory_decay
    (hπ : ∀ y, 0 < C.stationary.weight y)
    (variance κ : ℝ) (hvariance : 0 ≤ variance) (hκ : 0 ≤ κ) (_hκone : κ < 1)
    (hBackward : C.weightedL2Norm C.backwardReward ≤ Real.sqrt variance)
    (hForward : C.weightedL2Norm C.centeredMean ≤ Real.sqrt variance)
    (hcontract : ∀ f, C.stationary.expect f = 0 →
      C.weightedL2Norm (C.kernel.act f) ≤ κ * C.weightedL2Norm f)
    (ell : ℕ) (_hEll : 1 ≤ ell) :
    |C.trajectoryLagCovariance (ell - 1)| ≤
      variance * κ ^ (ell - 1) := by
  have hformula := (C.two_sided_memory_formula hπ ell _hEll).1
  rw [hformula]
  calc
    |C.weightedInner C.backwardReward
        (C.kernel.power (ell - 1) C.centeredMean)| ≤
        C.weightedL2Norm C.backwardReward *
          C.weightedL2Norm (C.kernel.power (ell - 1) C.centeredMean) :=
      C.abs_weightedInner_le _ _
    _ ≤ Real.sqrt variance *
        (κ ^ (ell - 1) * C.weightedL2Norm C.centeredMean) := by
      gcongr
      · exact C.weightedL2Norm_nonneg _
      · exact C.norm_power_centered_le κ hκ hcontract (ell - 1)
    _ ≤ Real.sqrt variance * (κ ^ (ell - 1) * Real.sqrt variance) := by
      gcongr
    _ = variance * κ ^ (ell - 1) := by
      calc
        Real.sqrt variance * (κ ^ (ell - 1) * Real.sqrt variance) =
            (Real.sqrt variance * Real.sqrt variance) * κ ^ (ell - 1) := by ring
        _ = variance * κ ^ (ell - 1) := by rw [Real.mul_self_sqrt hvariance]

/-- Memory decay from the standard finite reversible-kernel package: detailed
balance gives self-adjointness, while the absolute spectral gap supplies the
strict centered `L²` contraction. -/
theorem reversible_absoluteSpectralGap_memory_decay
    (hπ : ∀ y, 0 < C.stationary.weight y) (hrev : C.IsReversible)
    (variance κ : ℝ) (hvariance : 0 ≤ variance) (hκ : 0 ≤ κ) (hκone : κ < 1)
    (hBackward : C.weightedL2Norm C.backwardReward ≤ Real.sqrt variance)
    (hForward : C.weightedL2Norm C.centeredMean ≤ Real.sqrt variance)
    (hgap : C.HasAbsoluteSpectralGap κ)
    (ell : ℕ) (hEll : 1 ≤ ell) :
    (∀ f g, C.weightedInner f (C.kernel.act g) =
        C.weightedInner (C.kernel.act f) g) ∧
      |C.trajectoryLagCovariance (ell - 1)| ≤
        variance * κ ^ (ell - 1) := by
  constructor
  · exact C.reversible_self_adjoint hrev
  · exact C.spectral_gap_memory_decay hπ variance κ hvariance hκ hκone
      hBackward hForward (fun f hf =>
        C.absoluteSpectralGap_contract κ hκ hgap f hf) ell hEll

/-- Exact finite orthogonal collective/local decomposition.  The hypotheses
state that `P` and `Q` are complementary projections, that the kernel
preserves both ranges, and that the ranges are orthogonal for the stationary
weighted inner product. -/
theorem lumpable_memory_split
    (hπ : ∀ y, 0 < C.stationary.weight y)
    (P Q : (State → ℝ) → (State → ℝ))
    (hdecomp : ∀ f, f = P f + Q f)
    (hPid : ∀ f, P (P f) = P f) (hQid : ∀ f, Q (Q f) = Q f)
    (hPInv : ∀ f, P (C.kernel.act (P f)) = C.kernel.act (P f))
    (hQInv : ∀ f, Q (C.kernel.act (Q f)) = C.kernel.act (Q f))
    (hOrthPQ : ∀ f g, C.weightedInner (P f) (Q g) = 0)
    (hOrthQP : ∀ f g, C.weightedInner (Q f) (P g) = 0)
    (ell : ℕ) (_hEll : 1 ≤ ell) :
    C.trajectoryLagCovariance (ell - 1) =
      C.weightedInner (P C.backwardReward)
          (C.kernel.power (ell - 1) (P C.centeredMean)) +
        C.weightedInner (Q C.backwardReward)
          (C.kernel.power (ell - 1) (Q C.centeredMean)) := by
  have hPpower : ∀ n f, P (C.kernel.power n (P f)) =
      C.kernel.power n (P f) := by
    intro n
    induction n with
    | zero => exact hPid
    | succ n ih =>
        intro f
        rw [Kernel.power_succ, ← ih f]
        exact hPInv _
  have hQpower : ∀ n f, Q (C.kernel.power n (Q f)) =
      C.kernel.power n (Q f) := by
    intro n
    induction n with
    | zero => exact hQid
    | succ n ih =>
        intro f
        rw [Kernel.power_succ, ← ih f]
        exact hQInv _
  rw [(C.two_sided_memory_formula hπ ell _hEll).1]
  have hcrossPQ : C.weightedInner (P C.backwardReward)
      (C.kernel.power (ell - 1) (Q C.centeredMean)) = 0 := by
    rw [← hQpower (ell - 1) C.centeredMean]
    exact hOrthPQ _ _
  have hcrossQP : C.weightedInner (Q C.backwardReward)
      (C.kernel.power (ell - 1) (P C.centeredMean)) = 0 := by
    rw [← hPpower (ell - 1) C.centeredMean]
    exact hOrthQP _ _
  calc
    C.weightedInner C.backwardReward
        (C.kernel.power (ell - 1) C.centeredMean) =
      C.weightedInner (P C.backwardReward + Q C.backwardReward)
        (C.kernel.power (ell - 1) (P C.centeredMean + Q C.centeredMean)) := by
          rw [← hdecomp C.backwardReward, ← hdecomp C.centeredMean]
    _ = C.weightedInner (P C.backwardReward)
          (C.kernel.power (ell - 1) (P C.centeredMean)) +
        C.weightedInner (Q C.backwardReward)
          (C.kernel.power (ell - 1) (Q C.centeredMean)) := by
      rw [C.kernel.power_add, C.weightedInner_add_left,
        C.weightedInner_add_right, C.weightedInner_add_right,
        hcrossPQ, hcrossQP]
      ring

/-- The memory split from a genuine orthogonal reducing projection.  Thus the
projection identities, complementary projection, invariance of both ranges,
and vanishing cross terms need not be supplied separately. -/
theorem reducing_projection_memory_split
    (hπ : ∀ y, 0 < C.stationary.weight y)
    (P : Module.End ℝ (State → ℝ))
    (hPid : ∀ f, P (P f) = P f)
    (hSelfAdjoint : ∀ f g,
      C.weightedInner (P f) g = C.weightedInner f (P g))
    (hCommute : ∀ f, P (C.kernel.act f) = C.kernel.act (P f))
    (ell : ℕ) (hEll : 1 ≤ ell) :
    let Q : (State → ℝ) → (State → ℝ) := fun f => f - P f
    C.trajectoryLagCovariance (ell - 1) =
      C.weightedInner (P C.backwardReward)
          (C.kernel.power (ell - 1) (P C.centeredMean)) +
        C.weightedInner (Q C.backwardReward)
          (C.kernel.power (ell - 1) (Q C.centeredMean)) := by
  let Q : (State → ℝ) → (State → ℝ) := fun f => f - P f
  have hdecomp : ∀ f, f = P f + Q f := by
    intro f
    simp only [Q]
    abel
  have hQid : ∀ f, Q (Q f) = Q f := by
    intro f
    simp only [Q]
    rw [P.map_sub, hPid]
    abel
  have hPInv : ∀ f, P (C.kernel.act (P f)) = C.kernel.act (P f) := by
    intro f
    rw [hCommute, hPid]
  have hactzero : C.kernel.act (0 : State → ℝ) = 0 := by
    funext x
    unfold Kernel.act
    simp
  have hQInv : ∀ f, Q (C.kernel.act (Q f)) = C.kernel.act (Q f) := by
    intro f
    simp only [Q]
    rw [hCommute, P.map_sub, hPid]
    have hzero : P f - P f = 0 := sub_self _
    rw [hzero, hactzero, sub_zero]
  have hinnerSubRight (f g h : State → ℝ) :
      C.weightedInner f (g - h) = C.weightedInner f g - C.weightedInner f h := by
    unfold weightedInner
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Pi.sub_apply]
    ring
  have hinnerSubLeft (f g h : State → ℝ) :
      C.weightedInner (f - g) h = C.weightedInner f h - C.weightedInner g h := by
    unfold weightedInner
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Pi.sub_apply]
    ring
  have hOrthPQ : ∀ f g, C.weightedInner (P f) (Q g) = 0 := by
    intro f g
    rw [show Q g = g - P g by rfl, hinnerSubRight,
      hSelfAdjoint f g, hSelfAdjoint f (P g), hPid]
    ring
  have hOrthQP : ∀ f g, C.weightedInner (Q f) (P g) = 0 := by
    intro f g
    rw [show Q f = f - P f by rfl, hinnerSubLeft,
      hSelfAdjoint f (P g), hPid]
    ring
  exact C.lumpable_memory_split hπ P Q hdecomp hPid hQid hPInv hQInv
    hOrthPQ hOrthQP ell hEll

/-- Exact specialization of the residual-memory operator to one eigenmode
and its orthogonal remainder. -/
theorem collective_mode_decomposition
    (hπ : ∀ y, 0 < C.stationary.weight y)
    (phi gPerp : State -> ℝ) (theta b : ℝ)
    (hEigen : C.kernel.act phi = theta • phi)
    (hDecomp : C.centeredMean = b • phi + gPerp)
    (ell : ℕ) (hEll : 1 <= ell) :
    C.trajectoryLagCovariance (ell - 1) =
      C.stationary.expect (C.rewardOperator phi) * b * theta ^ (ell - 1) +
        C.stationary.expect
          (C.rewardOperator (C.kernel.power (ell - 1) gPerp)) := by
  have hPowerEigen : ∀ n : ℕ,
      C.kernel.power n phi = theta ^ n • phi := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Kernel.power_succ, ih, Kernel.act_smul, hEigen, pow_succ]
        simp only [smul_smul]
  rw [(C.two_sided_memory_formula hπ ell hEll).1]
  rw [hDecomp, Kernel.power_add, Kernel.power_smul, hPowerEigen]
  rw [C.weightedInner_add_right, C.weightedInner_smul_right]
  rw [C.weightedInner_smul_right]
  rw [← C.expect_rewardOperator_eq_weightedInner_backward hπ]
  rw [← C.expect_rewardOperator_eq_weightedInner_backward hπ]
  ring

/-- Family form of the collective-mode criterion, including the
nonvanishing fixed-lag limit.  Reversibility, centering, normalization, and
orthogonality are retained exactly as in Theorem `thm:collective-mode`; the
algebraic identity itself only needs the eigenvector equation. -/
theorem collective_mode_criterion
    (chains : ℕ -> RewardChain State)
    (phi gPerp : ℕ -> State -> ℝ) (theta b : ℕ -> ℝ)
    (ell : ℕ) (hEll : 1 <= ell)
    (hπ : ∀ d y, 0 < (chains d).stationary.weight y)
    (_hReversible : ∀ d, (chains d).IsReversible)
    (_hNormalized : ∀ d,
      (chains d).weightedL2Sq (phi d) = 1 ∧
        (chains d).stationary.expect (phi d) = 0)
    (hEigen : ∀ d, (chains d).kernel.act (phi d) = theta d • phi d)
    (hDecomp : ∀ d,
      (chains d).centeredMean = b d • phi d + gPerp d)
    (_hOrthogonal : ∀ d,
      (chains d).weightedInner (gPerp d) (phi d) = 0) :
    (∀ d,
      (chains d).trajectoryLagCovariance (ell - 1) =
        (chains d).stationary.expect ((chains d).rewardOperator (phi d)) *
            b d * theta d ^ (ell - 1) +
          (chains d).stationary.expect ((chains d).rewardOperator
            ((chains d).kernel.power (ell - 1) (gPerp d)))) ∧
    ∀ A B Theta : ℝ,
      Filter.Tendsto
        (fun d => (chains d).stationary.expect
          ((chains d).rewardOperator (phi d))) Filter.atTop (nhds A) ->
      Filter.Tendsto b Filter.atTop (nhds B) ->
      Filter.Tendsto theta Filter.atTop (nhds Theta) ->
      A ≠ 0 -> B ≠ 0 -> 0 < |Theta| ->
      Filter.Tendsto
        (fun d => (chains d).stationary.expect ((chains d).rewardOperator
          ((chains d).kernel.power (ell - 1) (gPerp d))))
        Filter.atTop (nhds 0) ->
      Filter.Tendsto
        (fun d => (chains d).trajectoryLagCovariance (ell - 1))
        Filter.atTop (nhds (A * B * Theta ^ (ell - 1))) ∧
      A * B * Theta ^ (ell - 1) ≠ 0 := by
  have hExact : ∀ d,
      (chains d).trajectoryLagCovariance (ell - 1) =
        (chains d).stationary.expect ((chains d).rewardOperator (phi d)) *
            b d * theta d ^ (ell - 1) +
          (chains d).stationary.expect ((chains d).rewardOperator
            ((chains d).kernel.power (ell - 1) (gPerp d))) := by
    intro d
    exact (chains d).collective_mode_decomposition (hπ d)
      (phi d) (gPerp d) (theta d) (b d) (hEigen d) (hDecomp d) ell hEll
  refine ⟨hExact, ?_⟩
  intro A B Theta hA hB hTheta hANe hBNe hThetaAbs hRemainder
  have hMain : Filter.Tendsto
      (fun d =>
        (chains d).stationary.expect ((chains d).rewardOperator (phi d)) *
          b d * theta d ^ (ell - 1))
      Filter.atTop (nhds (A * B * Theta ^ (ell - 1))) := by
    have hThetaPow : Filter.Tendsto (fun d => theta d ^ (ell - 1))
        Filter.atTop (nhds (Theta ^ (ell - 1))) :=
      (continuousAt_id.pow (ell - 1)).tendsto.comp hTheta
    simpa only [mul_assoc] using (hA.mul hB).mul hThetaPow
  constructor
  · rw [show (fun d => (chains d).trajectoryLagCovariance (ell - 1)) =
        (fun d =>
          (chains d).stationary.expect ((chains d).rewardOperator (phi d)) *
              b d * theta d ^ (ell - 1) +
            (chains d).stationary.expect ((chains d).rewardOperator
              ((chains d).kernel.power (ell - 1) (gPerp d)))) by
      funext d
      exact hExact d]
    simpa using hMain.add hRemainder
  · exact mul_ne_zero (mul_ne_zero hANe hBNe)
      (pow_ne_zero _ (abs_pos.mp hThetaAbs))

end RewardChain
end EmbeddedChain
end Renewal
