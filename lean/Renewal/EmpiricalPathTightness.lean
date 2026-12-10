import Renewal.PoissonExponentialBounds
import Renewal.AgeHamiltonian

/-!
# Jump-count control of empirical-path geometry

The stochastic clock estimates in `Renewal.PoissonExponentialBounds` become
path-space estimates only after one proves that a window containing few
small jumps has small path oscillation.  This file supplies that deterministic
bridge in an arbitrary normed additive commutative group and then transfers
the existing Poisson bounds to compact-containment and finite-window
oscillation events.
-/

open Set MeasureTheory
open scoped BigOperators NNReal

namespace Renewal.EmpiricalPathTightness

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E]

/-- An empirical average inherits any uniform absolute bound on its
summands. -/
theorem abs_empiricalAverage_le
    (d : ℕ) (hd : 0 < d) (g : Fin d → ℝ) (B : ℝ)
    (hg : ∀ i, |g i| ≤ B) :
    |AgeHamiltonian.empiricalAverage d g| ≤ B := by
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold AgeHamiltonian.empiricalAverage
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hdreal)]
  calc
    (1 / (d : ℝ)) * |∑ i, g i| ≤
        (1 / (d : ℝ)) * ∑ i, |g i| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (d : ℝ)) * ∑ _i : Fin d, B := by
      gcongr with i
      exact hg i
    _ = B := by
      simp [hdreal.ne']

/-- Resetting one particle changes every bounded empirical cylinder by at
most `2B/d`. -/
theorem abs_cylinder_resetAt_sub_le
    {Age : Type*} (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (zeroAge : Age) (f : Age → ℝ) (ages : Fin d → Age) (i : Fin d)
    (B : ℝ) (hf : ∀ age, |f age| ≤ B) :
    |AgeHamiltonian.cylinder d f
          (AgeHamiltonian.resetAt ages i zeroAge) -
        AgeHamiltonian.cylinder d f ages| ≤ 2 * B / d := by
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hinc := AgeHamiltonian.cylinder_reset_increment
    d hd zeroAge f ages i
  have hdiff :
      AgeHamiltonian.cylinder d f
            (AgeHamiltonian.resetAt ages i zeroAge) -
          AgeHamiltonian.cylinder d f ages =
        (f zeroAge - f (ages i)) / d := by
    apply (eq_div_iff (ne_of_gt hdreal)).2
    simpa [mul_comm] using hinc
  rw [hdiff, abs_div, abs_of_pos hdreal]
  have hnum : |f zeroAge - f (ages i)| ≤ 2 * B := by
    calc
      |f zeroAge - f (ages i)| ≤ |f zeroAge| + |f (ages i)| :=
        abs_sub _ _
      _ ≤ B + B := add_le_add (hf zeroAge) (hf (ages i))
      _ = 2 * B := by ring
  exact div_le_div_of_nonneg_right hnum hdreal.le

/-- Deterministic aging changes a Lipschitz empirical cylinder at speed at
most the same Lipschitz constant, uniformly in the particle number. -/
theorem abs_cylinder_ageFlow_sub_le
    (d : ℕ) (hd : 0 < d) (f : ℝ → ℝ) (ages : Fin d → ℝ)
    (L s t : ℝ) (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    |AgeHamiltonian.cylinder d f (fun i => ages i + t) -
        AgeHamiltonian.cylinder d f (fun i => ages i + s)| ≤
      L * |t - s| := by
  have hid :
      AgeHamiltonian.cylinder d f (fun i => ages i + t) -
          AgeHamiltonian.cylinder d f (fun i => ages i + s) =
        AgeHamiltonian.empiricalAverage d
          (fun i => f (ages i + t) - f (ages i + s)) := by
    unfold AgeHamiltonian.cylinder AgeHamiltonian.empiricalAverage
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  apply abs_empiricalAverage_le d hd
  intro i
  calc
    |f (ages i + t) - f (ages i + s)| ≤
        L * |(ages i + t) - (ages i + s)| :=
      hLip _ _
    _ = L * |t - s| := by ring_nf

/-- Deterministic aging and one-coordinate resets are the two operations of
a finite empirical-age trajectory. -/
inductive EmpiricalAgeOperation (d : ℕ)
  | flow (duration : ℝ)
  | reset (index : Fin d)

def applyEmpiricalAgeOperation
    {d : ℕ} [DecidableEq (Fin d)]
    (operation : EmpiricalAgeOperation d) (ages : Fin d → ℝ) :
    Fin d → ℝ :=
  match operation with
  | .flow duration => fun i => ages i + duration
  | .reset index => AgeHamiltonian.resetAt ages index 0

def applyEmpiricalAgeSchedule
    {d : ℕ} [DecidableEq (Fin d)]
    (operations : List (EmpiricalAgeOperation d)) (ages : Fin d → ℝ) :
    Fin d → ℝ :=
  operations.foldl
    (fun state operation => applyEmpiricalAgeOperation operation state) ages

/-- Total absolute physical flow inserted by a schedule. -/
def empiricalAgeFlowBudget {d : ℕ} :
    List (EmpiricalAgeOperation d) → ℝ
  | [] => 0
  | .flow duration :: operations =>
      |duration| + empiricalAgeFlowBudget operations
  | .reset _ :: operations => empiricalAgeFlowBudget operations

/-- Number of reset operations in a schedule. -/
def empiricalAgeResetCount {d : ℕ} :
    List (EmpiricalAgeOperation d) → ℕ
  | [] => 0
  | .flow _ :: operations => empiricalAgeResetCount operations
  | .reset _ :: operations => empiricalAgeResetCount operations + 1

theorem abs_cylinder_applyEmpiricalAgeOperation_sub_le
    (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (f : ℝ → ℝ) (ages : Fin d → ℝ)
    (operation : EmpiricalAgeOperation d) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    |AgeHamiltonian.cylinder d f
          (applyEmpiricalAgeOperation operation ages) -
        AgeHamiltonian.cylinder d f ages| ≤
      L * empiricalAgeFlowBudget [operation] +
        (2 * B / d) * (empiricalAgeResetCount [operation] : ℝ) := by
  cases operation with
  | flow duration =>
      simpa [applyEmpiricalAgeOperation, empiricalAgeFlowBudget,
        empiricalAgeResetCount] using
          abs_cylinder_ageFlow_sub_le d hd f ages L 0 duration hLip
  | reset index =>
      simpa [applyEmpiricalAgeOperation, empiricalAgeFlowBudget,
        empiricalAgeResetCount] using
          abs_cylinder_resetAt_sub_le d hd 0 f ages index B hf

/-- Telescoping path estimate: every bounded Lipschitz empirical cylinder is
controlled by elapsed-flow budget plus `2B/d` per reset. -/
theorem abs_cylinder_applyEmpiricalAgeSchedule_sub_le
    (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (f : ℝ → ℝ) (ages : Fin d → ℝ)
    (operations : List (EmpiricalAgeOperation d)) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    |AgeHamiltonian.cylinder d f
          (applyEmpiricalAgeSchedule operations ages) -
        AgeHamiltonian.cylinder d f ages| ≤
      L * empiricalAgeFlowBudget operations +
        (2 * B / d) * (empiricalAgeResetCount operations : ℝ) := by
  induction operations generalizing ages with
  | nil =>
      simp [applyEmpiricalAgeSchedule, empiricalAgeFlowBudget,
        empiricalAgeResetCount]
  | cons operation operations ih =>
      let after := applyEmpiricalAgeOperation operation ages
      have htail := ih after
      have hone :=
        abs_cylinder_applyEmpiricalAgeOperation_sub_le
          d hd f ages operation B L hf hLip
      have htriangle :
          |AgeHamiltonian.cylinder d f
                (applyEmpiricalAgeSchedule operations after) -
              AgeHamiltonian.cylinder d f ages| ≤
            |AgeHamiltonian.cylinder d f
                (applyEmpiricalAgeSchedule operations after) -
              AgeHamiltonian.cylinder d f after| +
            |AgeHamiltonian.cylinder d f after -
              AgeHamiltonian.cylinder d f ages| := by
        exact abs_sub_le _ _ _
      calc
        |AgeHamiltonian.cylinder d f
              (applyEmpiricalAgeSchedule (operation :: operations) ages) -
            AgeHamiltonian.cylinder d f ages| =
          |AgeHamiltonian.cylinder d f
              (applyEmpiricalAgeSchedule operations after) -
            AgeHamiltonian.cylinder d f ages| := by
              rfl
        _ ≤
            |AgeHamiltonian.cylinder d f
                (applyEmpiricalAgeSchedule operations after) -
              AgeHamiltonian.cylinder d f after| +
            |AgeHamiltonian.cylinder d f after -
              AgeHamiltonian.cylinder d f ages| :=
          htriangle
        _ ≤
            (L * empiricalAgeFlowBudget operations +
              (2 * B / d) * (empiricalAgeResetCount operations : ℝ)) +
            (L * empiricalAgeFlowBudget [operation] +
              (2 * B / d) *
                (empiricalAgeResetCount [operation] : ℝ)) :=
          add_le_add htail hone
        _ = L * empiricalAgeFlowBudget (operation :: operations) +
              (2 * B / d) *
                (empiricalAgeResetCount
                  (operation :: operations) : ℝ) := by
          cases operation <;>
            simp [empiricalAgeFlowBudget, empiricalAgeResetCount] <;> ring

/-- Chronological empirical-age schedule: age all coordinates to the next
event, reset its marked coordinate, and finally age to the observation
horizon. -/
def timestampedEmpiricalAgeSchedule
    {I : Type*} {d : ℕ} (time : I → ℝ) (index : I → Fin d) :
    ℝ → ℝ → List I → List (EmpiricalAgeOperation d)
  | previous, horizon, [] =>
      [.flow (horizon - previous)]
  | previous, horizon, label :: labels =>
      .flow (time label - previous) :: .reset (index label) ::
        timestampedEmpiricalAgeSchedule time index (time label) horizon labels

theorem empiricalAgeResetCount_timestampedSchedule
    {I : Type*} {d : ℕ} (time : I → ℝ) (index : I → Fin d)
    (previous horizon : ℝ) (labels : List I) :
    empiricalAgeResetCount
        (timestampedEmpiricalAgeSchedule
          time index previous horizon labels) =
      labels.length := by
  induction labels generalizing previous with
  | nil =>
      simp [timestampedEmpiricalAgeSchedule, empiricalAgeResetCount]
  | cons label labels ih =>
      simp [timestampedEmpiricalAgeSchedule, empiricalAgeResetCount, ih]

/-- For a valid chronological list, the flow budget telescopes exactly to
the elapsed physical time. -/
theorem empiricalAgeFlowBudget_timestampedSchedule
    {I : Type*} {d : ℕ} (time : I → ℝ) (index : I → Fin d)
    (previous horizon : ℝ) (labels : List I)
    (hprevious : previous ≤ horizon)
    (hsorted : labels.Pairwise (fun left right => time left ≤ time right))
    (hstart : ∀ label ∈ labels, previous ≤ time label)
    (horizonBound : ∀ label ∈ labels, time label ≤ horizon) :
    empiricalAgeFlowBudget
        (timestampedEmpiricalAgeSchedule
          time index previous horizon labels) =
      horizon - previous := by
  induction labels generalizing previous with
  | nil =>
      simp [timestampedEmpiricalAgeSchedule, empiricalAgeFlowBudget,
        abs_of_nonneg (sub_nonneg.mpr hprevious)]
  | cons label labels ih =>
      simp only [List.pairwise_cons] at hsorted
      have hfirst : previous ≤ time label := hstart label (by simp)
      have hlabelHorizon : time label ≤ horizon :=
        horizonBound label (by simp)
      have htailStart : ∀ next ∈ labels, time label ≤ time next :=
        hsorted.1
      have htailHorizon : ∀ next ∈ labels, time next ≤ horizon := by
        intro next hnext
        exact horizonBound next (by simp [hnext])
      rw [timestampedEmpiricalAgeSchedule]
      simp only [empiricalAgeFlowBudget]
      rw [abs_of_nonneg (sub_nonneg.mpr hfirst)]
      rw [ih (time label) hlabelHorizon hsorted.2 htailStart htailHorizon]
      ring

/-- Observable modulus for a complete chronological empirical-age schedule:
deterministic aging contributes `L (T-s)` and each reset contributes
`2B/d`. -/
theorem abs_cylinder_timestampedEmpiricalAgeSchedule_sub_le
    {I : Type*} (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (time : I → ℝ) (index : I → Fin d)
    (previous horizon : ℝ) (labels : List I)
    (hprevious : previous ≤ horizon)
    (hsorted : labels.Pairwise (fun left right => time left ≤ time right))
    (hstart : ∀ label ∈ labels, previous ≤ time label)
    (horizonBound : ∀ label ∈ labels, time label ≤ horizon)
    (f : ℝ → ℝ) (ages : Fin d → ℝ) (B L : ℝ)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    |AgeHamiltonian.cylinder d f
          (applyEmpiricalAgeSchedule
            (timestampedEmpiricalAgeSchedule
              time index previous horizon labels) ages) -
        AgeHamiltonian.cylinder d f ages| ≤
      L * (horizon - previous) +
        (2 * B / d) * (labels.length : ℝ) := by
  simpa [empiricalAgeFlowBudget_timestampedSchedule
      time index previous horizon labels hprevious hsorted hstart
        horizonBound,
    empiricalAgeResetCount_timestampedSchedule
      time index previous horizon labels] using
    abs_cylinder_applyEmpiricalAgeSchedule_sub_le d hd f ages
      (timestampedEmpiricalAgeSchedule
        time index previous horizon labels) B L hf hLip

/-- State after the first `n` increments of a pure-jump empirical path. -/
def jumpPartialState (initial : E) (increment : ℕ → E) (n : ℕ) : E :=
  initial + ∑ i ∈ Finset.range n, increment i

@[simp] theorem jumpPartialState_zero
    (initial : E) (increment : ℕ → E) :
    jumpPartialState initial increment 0 = initial := by
  simp [jumpPartialState]

/-- Difference of two partial states is the sum of the intervening jumps. -/
theorem jumpPartialState_sub_eq_sum_Ico
    (initial : E) (increment : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    jumpPartialState initial increment n -
        jumpPartialState initial increment m =
      ∑ i ∈ Finset.Ico m n, increment i := by
  unfold jumpPartialState
  rw [add_sub_add_left_eq_sub]
  exact (Finset.sum_Ico_eq_sub increment hmn).symm

/-- A uniform jump-size bound controls the distance accumulated between any
two count indices. -/
theorem dist_jumpPartialState_le_count
    (initial : E) (increment : ℕ → E) (jumpBound : ℝ)
    (hjump : ∀ i, ‖increment i‖ ≤ jumpBound)
    {m n : ℕ} (hmn : m ≤ n) :
    dist (jumpPartialState initial increment m)
        (jumpPartialState initial increment n) ≤
      ((n - m : ℕ) : ℝ) * jumpBound := by
  rw [dist_eq_norm, norm_sub_rev]
  rw [jumpPartialState_sub_eq_sum_Ico initial increment hmn]
  calc
    ‖∑ i ∈ Finset.Ico m n, increment i‖ ≤
        ∑ i ∈ Finset.Ico m n, ‖increment i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.Ico m n, jumpBound := by
      gcongr with i hi
      exact hjump i
    _ = ((n - m : ℕ) : ℝ) * jumpBound := by
      simp [Nat.card_Ico, hmn]

/-- Real-time pure-jump path obtained by evaluating the partial state at a
nondecreasing candidate-count process. -/
def jumpCountPath
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ) (t : ℝ) : E :=
  jumpPartialState initial increment (count t)

/-- The oscillation of a jump-count path over `[s,t]` is bounded by the
number of jumps in that window times the maximal jump size. -/
theorem dist_jumpCountPath_le_windowCount
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ)
    (jumpBound s t : ℝ)
    (hcount : Monotone count)
    (hjump : ∀ i, ‖increment i‖ ≤ jumpBound)
    (hst : s ≤ t) :
    dist (jumpCountPath initial increment count s)
        (jumpCountPath initial increment count t) ≤
      ((count t - count s : ℕ) : ℝ) * jumpBound := by
  exact dist_jumpPartialState_le_count initial increment jumpBound hjump
    (hcount hst)

/-- Empirical jumps of size at most `J/d` turn a window count below `d*η`
into an oscillation below `J*η`. -/
theorem dist_jumpCountPath_le_scaled_window
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ)
    (d J η s t : ℝ)
    (hd : 0 < d) (hJ : 0 ≤ J)
    (hcount : Monotone count)
    (hjump : ∀ i, ‖increment i‖ ≤ J / d)
    (hst : s ≤ t)
    (hwindow : ((count t - count s : ℕ) : ℝ) ≤ d * η) :
    dist (jumpCountPath initial increment count s)
        (jumpCountPath initial increment count t) ≤ J * η := by
  calc
    dist (jumpCountPath initial increment count s)
        (jumpCountPath initial increment count t) ≤
      ((count t - count s : ℕ) : ℝ) * (J / d) :=
        dist_jumpCountPath_le_windowCount initial increment count
          (J / d) s t hcount hjump hst
    _ ≤ (d * η) * (J / d) := by
      exact mul_le_mul_of_nonneg_right hwindow (div_nonneg hJ hd.le)
    _ = J * η := by field_simp [hd.ne']

/-- Compact-containment radius from the total jump count through a horizon. -/
theorem norm_jumpCountPath_le_totalCount
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ)
    (jumpBound t : ℝ)
    (hjump : ∀ i, ‖increment i‖ ≤ jumpBound) :
    ‖jumpCountPath initial increment count t‖ ≤
      ‖initial‖ + (count t : ℝ) * jumpBound := by
  calc
    ‖jumpCountPath initial increment count t‖ ≤
        ‖initial‖ +
          ‖jumpCountPath initial increment count t - initial‖ := by
      have htriangle := norm_add_le initial
        (jumpCountPath initial increment count t - initial)
      simpa only [add_sub_cancel] using htriangle
    _ ≤ ‖initial‖ + (count t : ℝ) * jumpBound := by
      gcongr
      have hdist := dist_jumpPartialState_le_count initial increment
        jumpBound hjump (Nat.zero_le (count t))
      simpa [jumpCountPath, dist_eq_norm, norm_sub_rev] using hdist

/-- Scaled total-count control implies a deterministic compact-containment
ball for the empirical path at the observation horizon. -/
theorem norm_jumpCountPath_le_scaled_total
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ)
    (d J η t : ℝ)
    (hd : 0 < d) (hJ : 0 ≤ J)
    (hjump : ∀ i, ‖increment i‖ ≤ J / d)
    (htotal : (count t : ℝ) ≤ d * η) :
    ‖jumpCountPath initial increment count t‖ ≤ ‖initial‖ + J * η := by
  calc
    ‖jumpCountPath initial increment count t‖ ≤
        ‖initial‖ + (count t : ℝ) * (J / d) :=
      norm_jumpCountPath_le_totalCount initial increment count (J / d) t hjump
    _ ≤ ‖initial‖ + (d * η) * (J / d) := by
      gcongr
    _ = ‖initial‖ + J * η := by field_simp [hd.ne']

/-- A single terminal count bound controls the whole path on a horizon when
the count is nondecreasing. -/
theorem norm_jumpCountPath_le_scaled_horizon
    (initial : E) (increment : ℕ → E) (count : ℝ → ℕ)
    (d J η T : ℝ)
    (hd : 0 < d) (hJ : 0 ≤ J)
    (hcount : Monotone count)
    (hjump : ∀ i, ‖increment i‖ ≤ J / d)
    (htotal : (count T : ℝ) ≤ d * η) :
    ∀ s ∈ Set.Iic T,
      ‖jumpCountPath initial increment count s‖ ≤ ‖initial‖ + J * η := by
  intro s hs
  apply norm_jumpCountPath_le_scaled_total
    initial increment count d J η s hd hJ hjump
  exact (Nat.cast_le.mpr (hcount hs)).trans htotal

/-- Leaving the deterministic compact-containment radius forces an excessive
total candidate count. -/
theorem compactContainment_bad_subset_totalCount
    {Ω : Type*} [MeasurableSpace Ω]
    (initial : Ω → E) (increment : Ω → ℕ → E)
    (count : Ω → ℝ → ℕ) (d J η t R : ℝ)
    (hd : 0 < d) (hJ : 0 ≤ J)
    (hinitial : ∀ ω, ‖initial ω‖ ≤ R)
    (hjump : ∀ ω i, ‖increment ω i‖ ≤ J / d) :
    {ω | R + J * η <
        ‖jumpCountPath (initial ω) (increment ω) (count ω) t‖} ⊆
      {ω | d * η < (count ω t : ℝ)} := by
  intro ω hbad
  change R + J * η <
    ‖jumpCountPath (initial ω) (increment ω) (count ω) t‖ at hbad
  by_contra hnot
  change ¬ d * η < (count ω t : ℝ) at hnot
  have htotal : (count ω t : ℝ) ≤ d * η := le_of_not_gt hnot
  have hbound := norm_jumpCountPath_le_scaled_total
    (initial ω) (increment ω) (count ω) d J η t hd hJ
    (hjump ω) htotal
  linarith [hinitial ω]

/-- Leaving the containment ball at any time before `T` forces an excessive
terminal count. -/
theorem uniformCompactContainment_bad_subset_totalCount
    {Ω : Type*} [MeasurableSpace Ω]
    (initial : Ω → E) (increment : Ω → ℕ → E)
    (count : Ω → ℝ → ℕ) (d J η T R : ℝ)
    (hd : 0 < d) (hJ : 0 ≤ J)
    (hcount : ∀ ω, Monotone (count ω))
    (hinitial : ∀ ω, ‖initial ω‖ ≤ R)
    (hjump : ∀ ω i, ‖increment ω i‖ ≤ J / d) :
    {ω | ∃ s ∈ Set.Iic T,
        R + J * η <
          ‖jumpCountPath (initial ω) (increment ω) (count ω) s‖} ⊆
      {ω | d * η < (count ω T : ℝ)} := by
  intro ω hbad
  rcases hbad with ⟨s, hs, hescape⟩
  by_contra hnot
  change ¬ d * η < (count ω T : ℝ) at hnot
  have htotal : (count ω T : ℝ) ≤ d * η := le_of_not_gt hnot
  have hbound := norm_jumpCountPath_le_scaled_horizon
    (initial ω) (increment ω) (count ω) d J η T hd hJ
    (hcount ω) (hjump ω) htotal s hs
  linarith [hinitial ω]

/-- Poisson compact-containment bound for a path with jumps of size `J/d`.
The conclusion is a genuine path event, not merely a count tail. -/
theorem poisson_jumpPath_compactContainment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (initial : Ω → E) (increment : Ω → ℕ → E)
    (count : Ω → ℝ → ℕ)
    (d α η J t R : ℝ)
    (hd : 0 < d) (hα : 0 < α) (hη : 0 < η) (hαη : α ≤ η)
    (hJ : 0 ≤ J)
    (hinitial : ∀ ω, ‖initial ω‖ ≤ R)
    (hjump : ∀ ω i, ‖increment ω i‖ ≤ J / d)
    (hlaw : HasLaw (fun ω => count ω t)
      (poissonMeasure ⟨d * α, mul_nonneg hd.le hα.le⟩) P) :
    P.real {ω | R + J * η <
        ‖jumpCountPath (initial ω) (increment ω) (count ω) t‖} ≤
      Real.exp (-d * (η * Real.log (η / α) - η + α)) := by
  calc
    P.real {ω | R + J * η <
        ‖jumpCountPath (initial ω) (increment ω) (count ω) t‖} ≤
      P.real {ω | d * η ≤ (count ω t : ℝ)} := by
        apply measureReal_mono
          ((compactContainment_bad_subset_totalCount initial increment
          count d J η t R hd hJ hinitial hjump).trans
            (by
              intro ω hω
              change d * η ≤ (count ω t : ℝ)
              exact hω.le))
          (measure_ne_top P _)
    _ = (poissonMeasure
          ⟨d * α, mul_nonneg hd.le hα.le⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} := by
      exact hlaw.measureReal_eq
        (p := fun n : ℕ => d * η ≤ (n : ℝ)) MeasurableSet.of_discrete
    _ ≤ Real.exp (-d * (η * Real.log (η / α) - η + α)) :=
      PoissonExponentialBounds.poisson_scaled_entropy_upper_tail
        d α η hd.le hα hη hαη

/-- Uniform-in-time Poisson compact containment on the full horizon
`(-∞,T]` for a nondecreasing jump count. -/
theorem poisson_jumpPath_uniformCompactContainment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (initial : Ω → E) (increment : Ω → ℕ → E)
    (count : Ω → ℝ → ℕ)
    (d α η J T R : ℝ)
    (hd : 0 < d) (hα : 0 < α) (hη : 0 < η) (hαη : α ≤ η)
    (hJ : 0 ≤ J)
    (hcount : ∀ ω, Monotone (count ω))
    (hinitial : ∀ ω, ‖initial ω‖ ≤ R)
    (hjump : ∀ ω i, ‖increment ω i‖ ≤ J / d)
    (hlaw : HasLaw (fun ω => count ω T)
      (poissonMeasure ⟨d * α, mul_nonneg hd.le hα.le⟩) P) :
    P.real {ω | ∃ s ∈ Set.Iic T,
        R + J * η <
          ‖jumpCountPath (initial ω) (increment ω) (count ω) s‖} ≤
      Real.exp (-d * (η * Real.log (η / α) - η + α)) := by
  calc
    P.real {ω | ∃ s ∈ Set.Iic T,
        R + J * η <
          ‖jumpCountPath (initial ω) (increment ω) (count ω) s‖} ≤
      P.real {ω | d * η ≤ (count ω T : ℝ)} := by
        apply measureReal_mono
          ((uniformCompactContainment_bad_subset_totalCount
            initial increment count d J η T R hd hJ hcount hinitial hjump).trans
            (by
              intro ω hω
              change d * η ≤ (count ω T : ℝ)
              exact hω.le))
          (measure_ne_top P _)
    _ = (poissonMeasure
          ⟨d * α, mul_nonneg hd.le hα.le⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} := by
      exact hlaw.measureReal_eq
        (p := fun n : ℕ => d * η ≤ (n : ℝ)) MeasurableSet.of_discrete
    _ ≤ Real.exp (-d * (η * Real.log (η / α) - η + α)) :=
      PoissonExponentialBounds.poisson_scaled_entropy_upper_tail
        d α η hd.le hα hη hαη

/-- If every excessive oscillation is witnessed by one of finitely many
windows, the finite Poisson union estimate yields an exponential path
modulus bound. -/
theorem poisson_jumpPath_finiteWindow_modulus
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (windowCount : I → Ω → ℕ) (badOscillation : Set Ω)
    (d α η : ℝ)
    (hd : 0 ≤ d) (hα : 0 < α) (hη : 0 < η) (hαη : α ≤ η)
    (hbad : badOscillation ⊆
      ⋃ i : I, {ω | d * η ≤ (windowCount i ω : ℝ)})
    (hlaw : ∀ i, HasLaw (windowCount i)
      (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩) P) :
    P.real badOscillation ≤
      Fintype.card I *
        Real.exp (-d * (η * Real.log (η / α) - η + α)) :=
  PoissonExponentialBounds.bad_event_le_finite_poisson_window_union
    P windowCount badOscillation d α η hd hα hη hαη hbad hlaw

/-- Concrete finite-window modulus transfer for bounded empirical
cylinders.  If deterministic aging uses at most `L*windowLength` and every
reset contributes at most `2B/d`, then a cylinder oscillation above
`epsilon` forces a Poisson-excessive reset count as soon as
`L*windowLength + 2B*eta ≤ epsilon`. -/
theorem poisson_empiricalCylinder_finiteWindow_modulus
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (windowCount : I → Ω → ℕ)
    (oscillation : I → Ω → ℝ)
    (d α η B L windowLength epsilon : ℝ)
    (hd : 0 < d) (hα : 0 < α) (hη : 0 < η) (hαη : α ≤ η)
    (hB : 0 ≤ B)
    (hbudget : L * windowLength + 2 * B * η ≤ epsilon)
    (hoscillation : ∀ i ω,
      oscillation i ω ≤
        L * windowLength + (2 * B / d) * (windowCount i ω : ℝ))
    (hlaw : ∀ i, HasLaw (windowCount i)
      (poissonMeasure ⟨d * α, mul_nonneg hd.le hα.le⟩) P) :
    P.real (⋃ i : I, {ω | epsilon < oscillation i ω}) ≤
      Fintype.card I *
        Real.exp (-d * (η * Real.log (η / α) - η + α)) := by
  apply poisson_jumpPath_finiteWindow_modulus P windowCount
    (⋃ i : I, {ω | epsilon < oscillation i ω})
    d α η hd.le hα hη hαη
  · intro ω hbad
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbad
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change d * η ≤ (windowCount i ω : ℝ)
    by_contra hnot
    have hcount : (windowCount i ω : ℝ) ≤ d * η :=
      le_of_not_ge hnot
    have hcoef : 0 ≤ 2 * B / d := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hcount hcoef
    have hid : (2 * B / d) * (d * η) = 2 * B * η := by
      field_simp [hd.ne']
    rw [hid] at hscaled
    have hscaled' :
        L * windowLength + (2 * B / d) * (windowCount i ω : ℝ) ≤
          L * windowLength + 2 * B * η := by
      simpa [add_comm] using
        (add_le_add_left hscaled (L * windowLength))
    have hupper := (hoscillation i ω).trans hscaled'
    change epsilon < oscillation i ω at hi
    linarith
  · exact hlaw

end Renewal.EmpiricalPathTightness
