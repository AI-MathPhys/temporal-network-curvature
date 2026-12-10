import Mathlib

/-! # Sound exact-rational interval expression checker

Intervals are represented as rational center-radius balls.  Evaluation is
computable, while the theorems below prove that every computed enclosure is
sound.  This is the checker core needed by the external K=2 traces.
-/

namespace Renewal.Certificates

/-- An exact rational interval represented by center and nonnegative radius. -/
structure RatBall where
  center : ℚ
  radius : ℚ
  radius_nonneg : 0 ≤ radius
  deriving DecidableEq

namespace RatBall

/-- Membership in a rational interval ball. -/
def Contains (I : RatBall) (x : ℚ) : Prop :=
  |x - I.center| ≤ I.radius

/-- Lower endpoint. -/
def lower (I : RatBall) : ℚ := I.center - I.radius

/-- Upper endpoint. -/
def upper (I : RatBall) : ℚ := I.center + I.radius

/-- Degenerate interval containing one rational. -/
def point (x : ℚ) : RatBall where
  center := x
  radius := 0
  radius_nonneg := le_rfl

/-- Minkowski sum. -/
def add (I J : RatBall) : RatBall where
  center := I.center + J.center
  radius := I.radius + J.radius
  radius_nonneg := add_nonneg I.radius_nonneg J.radius_nonneg

/-- Additive inverse. -/
def neg (I : RatBall) : RatBall where
  center := -I.center
  radius := I.radius
  radius_nonneg := I.radius_nonneg

/-- Minkowski difference. -/
def sub (I J : RatBall) : RatBall := add I (neg J)

/-- Sound center-radius product enclosure. -/
def mul (I J : RatBall) : RatBall where
  center := I.center * J.center
  radius := |I.center| * J.radius + |J.center| * I.radius + I.radius * J.radius
  radius_nonneg := add_nonneg
    (add_nonneg
      (mul_nonneg (abs_nonneg _) J.radius_nonneg)
      (mul_nonneg (abs_nonneg _) I.radius_nonneg))
    (mul_nonneg I.radius_nonneg J.radius_nonneg)

@[simp] theorem point_contains (x : ℚ) : (point x).Contains x := by
  simp [Contains, point]

theorem add_contains {I J : RatBall} {x y : ℚ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x + y) := by
  unfold Contains add at *
  calc
    |x + y - (I.center + J.center)| =
        |(x - I.center) + (y - J.center)| := by
      apply congrArg abs
      ring
    _ ≤ |x - I.center| + |y - J.center| := abs_add_le _ _
    _ ≤ I.radius + J.radius := add_le_add hx hy

theorem neg_contains {I : RatBall} {x : ℚ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  unfold Contains neg at *
  simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hx

theorem sub_contains {I J : RatBall} {x y : ℚ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x - y) := by
  simpa [sub_eq_add_neg, sub] using add_contains hx (neg_contains hy)

theorem mul_contains {I J : RatBall} {x y : ℚ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x * y) := by
  unfold Contains mul at *
  calc
    |x * y - I.center * J.center| =
        |I.center * (y - J.center) + J.center * (x - I.center) +
          (x - I.center) * (y - J.center)| := by
      apply congrArg abs
      ring
    _ ≤ |I.center * (y - J.center) + J.center * (x - I.center)| +
        |(x - I.center) * (y - J.center)| := abs_add_le _ _
    _ ≤ (|I.center * (y - J.center)| + |J.center * (x - I.center)|) +
        |(x - I.center) * (y - J.center)| := by
      gcongr
      exact abs_add_le _ _
    _ = (|I.center| * |y - J.center| + |J.center| * |x - I.center|) +
        |x - I.center| * |y - J.center| := by simp only [abs_mul]
    _ ≤ (|I.center| * J.radius + |J.center| * I.radius) +
        I.radius * J.radius := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) I.radius_nonneg)

/-- Membership implies the endpoint inequalities. -/
theorem bounds_of_contains {I : RatBall} {x : ℚ} (hx : I.Contains x) :
    I.lower ≤ x ∧ x ≤ I.upper := by
  have habs := abs_le.mp hx
  unfold lower upper
  constructor <;> linarith

/-- Boolean test that an interval lies at or below zero. -/
def certifiesNonpos (I : RatBall) : Bool := decide (I.upper ≤ 0)

/-- Soundness of the nonpositivity test. -/
theorem nonpos_of_certifiesNonpos {I : RatBall} {x : ℚ}
    (hx : I.Contains x) (hcheck : I.certifiesNonpos = true) : x ≤ 0 := by
  have hu : I.upper ≤ 0 := of_decide_eq_true hcheck
  exact (bounds_of_contains hx).2.trans hu

end RatBall

/-- Reified rational arithmetic expressions used by certificate traces. -/
inductive RatExpr where
  | var : ℕ → RatExpr
  | constant : ℚ → RatExpr
  | add : RatExpr → RatExpr → RatExpr
  | neg : RatExpr → RatExpr
  | mul : RatExpr → RatExpr → RatExpr
  deriving DecidableEq, Repr

namespace RatExpr

/-- Exact evaluation of a reified expression. -/
def eval (vars : ℕ → ℚ) : RatExpr → ℚ
  | var n => vars n
  | constant q => q
  | add e f => eval vars e + eval vars f
  | neg e => -eval vars e
  | mul e f => eval vars e * eval vars f

/-- Interval evaluation of a reified expression. -/
def evalBall (vars : ℕ → RatBall) : RatExpr → RatBall
  | var n => vars n
  | constant q => RatBall.point q
  | add e f => (evalBall vars e).add (evalBall vars f)
  | neg e => (evalBall vars e).neg
  | mul e f => (evalBall vars e).mul (evalBall vars f)

/-- Fundamental theorem of the checker: interval evaluation encloses exact
evaluation for every assignment enclosed by the input boxes. -/
theorem evalBall_sound (vars : ℕ → RatBall) (values : ℕ → ℚ)
    (hvars : ∀ n, (vars n).Contains (values n)) (e : RatExpr) :
    (evalBall vars e).Contains (eval values e) := by
  induction e with
  | var n => exact hvars n
  | constant q => exact RatBall.point_contains q
  | add e f he hf => exact RatBall.add_contains he hf
  | neg e he => exact RatBall.neg_contains he
  | mul e f he hf => exact RatBall.mul_contains he hf

/-- A successful Boolean interval check proves the exact expression is
nonpositive for every enclosed assignment. -/
theorem nonpos_of_check (vars : ℕ → RatBall) (values : ℕ → ℚ)
    (hvars : ∀ n, (vars n).Contains (values n)) (e : RatExpr)
    (hcheck : (evalBall vars e).certifiesNonpos = true) :
    eval values e ≤ 0 :=
  RatBall.nonpos_of_certifiesNonpos (evalBall_sound vars values hvars e) hcheck

end RatExpr
end Renewal.Certificates
