import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite killed kernels and exact quasi-stationary switching
-/

open scoped BigOperators ENNReal

namespace Renewal.QSDSwitching

variable {State : Type*} [Fintype State]

structure KilledKernel (State : Type*) [Fintype State] where
  weight : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  row_le_one : ∀ x, ∑ y, weight x y ≤ 1

def KilledKernel.actLaw (K : KilledKernel State) (α : State → ℝ) (y : State) : ℝ :=
  ∑ x, α x * K.weight x y

def KilledKernel.iterateLaw (K : KilledKernel State) : ℕ → (State → ℝ) → State → ℝ
  | 0, α => α
  | n + 1, α => K.actLaw (K.iterateLaw n α)

def IsQuasiStationary (K : KilledKernel State) (α : State → ℝ) (p : ℝ) : Prop :=
  K.actLaw α = fun y => (1 - p) * α y

theorem iterateLaw_eq_geometric (K : KilledKernel State) (α : State → ℝ)
    (p : ℝ) (hQSD : IsQuasiStationary K α p) (n : ℕ) :
    K.iterateLaw n α = fun y => (1 - p) ^ n * α y := by
  induction n with
  | zero =>
      simp [KilledKernel.iterateLaw]
  | succ n ih =>
      funext y
      simp only [KilledKernel.iterateLaw, ih, KilledKernel.actLaw]
      rw [show (∑ x, ((1 - p) ^ n * α x) * K.weight x y) =
          (1 - p) ^ n * ∑ x, α x * K.weight x y by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring]
      have hpoint := congrFun hQSD y
      unfold KilledKernel.actLaw at hpoint
      rw [hpoint]
      ring

def survivalProbability (K : KilledKernel State) (α : State → ℝ) (n : ℕ) : ℝ :=
  ∑ y, K.iterateLaw n α y

theorem qsd_survival_probability (K : KilledKernel State) (α : State → ℝ)
    (p : ℝ) (hTotal : ∑ y, α y = 1) (hQSD : IsQuasiStationary K α p)
    (n : ℕ) :
    survivalProbability K α n = (1 - p) ^ n := by
  rw [survivalProbability, iterateLaw_eq_geometric K α p hQSD n,
    ← Finset.mul_sum, hTotal, mul_one]

noncomputable def expectedExitTime (K : KilledKernel State) (α : State → ℝ) : ℝ :=
  ∑' n : ℕ, survivalProbability K α n

/-- Exact switching law under a finite quasi-stationary phase: the killed
survival mass is geometric and its tail-sum mean is `1 / p`. -/
theorem qsd_exact_switching_rate (K : KilledKernel State) (α : State → ℝ)
    (p : ℝ) (hp : 0 < p) (hpOne : p ≤ 1)
    (hTotal : ∑ y, α y = 1) (hQSD : IsQuasiStationary K α p) :
    (∀ n, survivalProbability K α n = (1 - p) ^ n) ∧
      expectedExitTime K α = 1 / p := by
  constructor
  · exact qsd_survival_probability K α p hTotal hQSD
  · unfold expectedExitTime
    simp_rw [qsd_survival_probability K α p hTotal hQSD]
    rw [tsum_geometric_of_lt_one]
    · rw [show 1 - (1 - p) = p by ring]
      simp [one_div]
    · linarith
    · linarith

theorem KilledKernel.iterateLaw_nonneg (K : KilledKernel State)
    (α : State → ℝ) (hα : ∀ x, 0 ≤ α x) :
    ∀ n x, 0 ≤ K.iterateLaw n α x := by
  intro n
  induction n with
  | zero => simpa [KilledKernel.iterateLaw] using hα
  | succ n ih =>
      intro y
      simp only [KilledKernel.iterateLaw, KilledKernel.actLaw]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (K.nonneg x y)

theorem KilledKernel.sum_actLaw (K : KilledKernel State)
    (α : State → ℝ) :
    ∑ y, K.actLaw α y = ∑ x, α x * ∑ y, K.weight x y := by
  classical
  unfold KilledKernel.actLaw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

theorem KilledKernel.survival_succ_lower (K : KilledKernel State)
    (α : State → ℝ) (ε : ℝ)
    (hα : ∀ x, 0 ≤ α x)
    (hStay : ∀ x, 1 - ε ≤ ∑ y, K.weight x y) :
    (1 - ε) * survivalProbability K α 0 ≤ survivalProbability K α 1 := by
  rw [survivalProbability, survivalProbability, KilledKernel.iterateLaw,
    KilledKernel.iterateLaw, K.sum_actLaw]
  calc
    (1 - ε) * ∑ x, α x = ∑ x, α x * (1 - ε) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, α x * ∑ y, K.weight x y :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hStay x) (hα x)

noncomputable def expectedExitTimeENN
    (K : KilledKernel State) (α : State → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (survivalProbability K α n)

/-- A uniform one-step exit bound gives the manuscript's geometric residence
tail and reciprocal lower bound on the mean exit time.  The `ENNReal` mean
correctly allows an infinite residence time. -/
theorem metastable_residence_lower_bound
    (K : KilledKernel State) (α : State → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hεone : ε < 1)
    (hα : ∀ x, 0 ≤ α x) (hTotal : ∑ x, α x = 1)
    (hStay : ∀ x, 1 - ε ≤ ∑ y, K.weight x y) :
    (∀ n, (1 - ε) ^ n ≤ survivalProbability K α n) ∧
      ENNReal.ofReal (1 / ε) ≤ expectedExitTimeENN K α := by
  have hbase : ∀ n, (1 - ε) ^ n ≤ survivalProbability K α n := by
    intro n
    induction n with
    | zero => simp [survivalProbability, KilledKernel.iterateLaw, hTotal]
    | succ n ih =>
        have hnonneg := K.iterateLaw_nonneg α hα n
        have hstep := K.survival_succ_lower (K.iterateLaw n α) ε hnonneg hStay
        simp only [survivalProbability, KilledKernel.iterateLaw] at hstep ⊢
        calc
          (1 - ε) ^ (n + 1) = (1 - ε) * (1 - ε) ^ n := by ring
          _ ≤ (1 - ε) * ∑ y, K.iterateLaw n α y := by
            exact mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ∑ y, K.actLaw (K.iterateLaw n α) y := hstep
  refine ⟨hbase, ?_⟩
  have hgeom : Summable (fun n : ℕ => (1 - ε) ^ n) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 - ε) ^ n := fun n => pow_nonneg (by linarith) n
  calc
    ENNReal.ofReal (1 / ε) = ∑' n : ℕ, ENNReal.ofReal ((1 - ε) ^ n) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hgeom,
        tsum_geometric_of_lt_one (by linarith) (by linarith)]
      congr 1
      rw [show 1 - (1 - ε) = ε by ring]
      field_simp [ne_of_gt hε]
    _ ≤ expectedExitTimeENN K α := by
      exact ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hbase n)

end Renewal.QSDSwitching
