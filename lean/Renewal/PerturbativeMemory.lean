import Mathlib

/-!
# Perturbative local memory

The covariance evaluation is trilinear in the invariant functional, the
reward operator, and the centered conditional reward.  This file proves the
first-order expansion with a uniform quadratic remainder.
-/

namespace Renewal
namespace PerturbativeMemory

/-- A bounded real trilinear evaluation on three normed spaces. -/
structure BoundedTrilinear
    (P R G : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  eval : P → R → G → ℝ
  map_add_left : ∀ p q r g, eval (p + q) r g = eval p r g + eval q r g
  map_smul_left : ∀ c p r g, eval (c • p) r g = c * eval p r g
  map_add_middle : ∀ p r s g, eval p (r + s) g = eval p r g + eval p s g
  map_smul_middle : ∀ c p r g, eval p (c • r) g = c * eval p r g
  map_add_right : ∀ p r g h, eval p r (g + h) = eval p r g + eval p r h
  map_smul_right : ∀ c p r g, eval p r (c • g) = c * eval p r g
  bound : ∀ p r g, |eval p r g| ≤ ‖p‖ * ‖r‖ * ‖g‖

variable {P R G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem BoundedTrilinear.map_sub_left (T : BoundedTrilinear P R G)
    (p q : P) (r : R) (g : G) :
    T.eval (p - q) r g = T.eval p r g - T.eval q r g := by
  rw [sub_eq_add_neg, T.map_add_left, ← neg_one_smul ℝ q,
    T.map_smul_left]
  ring

theorem BoundedTrilinear.map_sub_middle (T : BoundedTrilinear P R G)
    (p : P) (r s : R) (g : G) :
    T.eval p (r - s) g = T.eval p r g - T.eval p s g := by
  rw [sub_eq_add_neg, T.map_add_middle, ← neg_one_smul ℝ s,
    T.map_smul_middle]
  ring

theorem BoundedTrilinear.map_sub_right (T : BoundedTrilinear P R G)
    (p : P) (r : R) (g h : G) :
    T.eval p r (g - h) = T.eval p r g - T.eval p r h := by
  rw [sub_eq_add_neg, T.map_add_right, ← neg_one_smul ℝ h,
    T.map_smul_right]
  ring

/-- The first-order local-memory coefficient from the manuscript. -/
def localCoefficient (T : BoundedTrilinear P R G)
    (p₀ p₁ : P) (r₀ r₁ : R) (g₀ g₁ : G) : ℝ :=
  T.eval p₁ r₀ g₀ + T.eval p₀ r₁ g₀ + T.eval p₀ r₀ g₁

/-- Explicit operator-norm version of perturbative local residual memory.
Each expansion has a remainder `ε²` times a uniformly bounded vector.  The
constant `23 L³` is deliberately coarse but uniform and fully explicit. -/
theorem perturbative_local_memory
    (T : BoundedTrilinear P R G)
    (pε p₀ p₁ ep : P) (rε r₀ r₁ er : R) (gε g₀ g₁ eg : G)
    (ε L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L)
    (hpε : pε = p₀ + ε • p₁ + ε ^ 2 • ep)
    (hrε : rε = r₀ + ε • r₁ + ε ^ 2 • er)
    (hgε : gε = g₀ + ε • g₁ + ε ^ 2 • eg)
    (hp₀ : ‖p₀‖ ≤ L) (hp₁ : ‖p₁‖ ≤ L) (hep : ‖ep‖ ≤ L)
    (hr₀ : ‖r₀‖ ≤ L) (hr₁ : ‖r₁‖ ≤ L) (her : ‖er‖ ≤ L)
    (hg₀ : ‖g₀‖ ≤ L) (hg₁ : ‖g₁‖ ≤ L) (heg : ‖eg‖ ≤ L)
    (hzero : T.eval p₀ r₀ g₀ = 0) :
    |T.eval pε rε gε - ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁| ≤
      23 * L ^ 3 * ε ^ 2 := by
  let pA := p₀ + ε • p₁
  let rA := r₀ + ε • r₁
  let gA := g₀ + ε • g₁
  have hεabs : |ε| = ε := abs_of_nonneg hε0
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hpA : ‖pA‖ ≤ 2 * L := by
    dsimp [pA]
    calc
      ‖p₀ + ε • p₁‖ ≤ ‖p₀‖ + ‖ε • p₁‖ := norm_add_le _ _
      _ = ‖p₀‖ + ε * ‖p₁‖ := by rw [norm_smul, Real.norm_eq_abs, hεabs]
      _ ≤ L + 1 * L := add_le_add hp₀
        (mul_le_mul hε1 hp₁ (norm_nonneg _) (by norm_num))
      _ = 2 * L := by ring
  have hrA : ‖rA‖ ≤ 2 * L := by
    dsimp [rA]
    calc
      ‖r₀ + ε • r₁‖ ≤ ‖r₀‖ + ‖ε • r₁‖ := norm_add_le _ _
      _ = ‖r₀‖ + ε * ‖r₁‖ := by rw [norm_smul, Real.norm_eq_abs, hεabs]
      _ ≤ L + 1 * L := add_le_add hr₀
        (mul_le_mul hε1 hr₁ (norm_nonneg _) (by norm_num))
      _ = 2 * L := by ring
  have hgA : ‖gA‖ ≤ 2 * L := by
    dsimp [gA]
    calc
      ‖g₀ + ε • g₁‖ ≤ ‖g₀‖ + ‖ε • g₁‖ := norm_add_le _ _
      _ = ‖g₀‖ + ε * ‖g₁‖ := by rw [norm_smul, Real.norm_eq_abs, hεabs]
      _ ≤ L + 1 * L := add_le_add hg₀
        (mul_le_mul hε1 hg₁ (norm_nonneg _) (by norm_num))
      _ = 2 * L := by ring
  have hpεBound : ‖pε‖ ≤ 3 * L := by
    rw [hpε]
    calc
      ‖p₀ + ε • p₁ + ε ^ 2 • ep‖ ≤ ‖pA‖ + ‖ε ^ 2 • ep‖ := by
        dsimp [pA]
        exact norm_add_le _ _
      _ = ‖pA‖ + ε ^ 2 * ‖ep‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ 2 * L + 1 * L := add_le_add hpA
        (mul_le_mul hεsq hep (norm_nonneg _) (by norm_num))
      _ = 3 * L := by ring
  have hrεBound : ‖rε‖ ≤ 3 * L := by
    rw [hrε]
    calc
      ‖r₀ + ε • r₁ + ε ^ 2 • er‖ ≤ ‖rA‖ + ‖ε ^ 2 • er‖ := by
        dsimp [rA]
        exact norm_add_le _ _
      _ = ‖rA‖ + ε ^ 2 * ‖er‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ 2 * L + 1 * L := add_le_add hrA
        (mul_le_mul hεsq her (norm_nonneg _) (by norm_num))
      _ = 3 * L := by ring
  have hgεBound : ‖gε‖ ≤ 3 * L := by
    rw [hgε]
    calc
      ‖g₀ + ε • g₁ + ε ^ 2 • eg‖ ≤ ‖gA‖ + ‖ε ^ 2 • eg‖ := by
        dsimp [gA]
        exact norm_add_le _ _
      _ = ‖gA‖ + ε ^ 2 * ‖eg‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ 2 * L + 1 * L := add_le_add hgA
        (mul_le_mul hεsq heg (norm_nonneg _) (by norm_num))
      _ = 3 * L := by ring
  have hdp : ‖pε - pA‖ ≤ ε ^ 2 * L := by
    rw [hpε]
    dsimp [pA]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left hep (sq_nonneg ε)
  have hdr : ‖rε - rA‖ ≤ ε ^ 2 * L := by
    rw [hrε]
    dsimp [rA]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left her (sq_nonneg ε)
  have hdg : ‖gε - gA‖ ≤ ε ^ 2 * L := by
    rw [hgε]
    dsimp [gA]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left heg (sq_nonneg ε)
  have htel : T.eval pε rε gε - T.eval pA rA gA =
      T.eval (pε - pA) rε gε + T.eval pA (rε - rA) gε +
        T.eval pA rA (gε - gA) := by
    rw [T.map_sub_left, T.map_sub_middle, T.map_sub_right]
    ring
  have hactual : |T.eval pε rε gε - T.eval pA rA gA| ≤
      19 * L ^ 3 * ε ^ 2 := by
    have hfirst : |T.eval (pε - pA) rε gε| ≤
        (ε ^ 2 * L) * (3 * L) * (3 * L) := by
      calc
        _ ≤ ‖pε - pA‖ * ‖rε‖ * ‖gε‖ := T.bound _ _ _
        _ ≤ (ε ^ 2 * L) * (3 * L) * (3 * L) := by gcongr
    have hsecond : |T.eval pA (rε - rA) gε| ≤
        (2 * L) * (ε ^ 2 * L) * (3 * L) := by
      calc
        _ ≤ ‖pA‖ * ‖rε - rA‖ * ‖gε‖ := T.bound _ _ _
        _ ≤ (2 * L) * (ε ^ 2 * L) * (3 * L) := by gcongr
    have hthird : |T.eval pA rA (gε - gA)| ≤
        (2 * L) * (2 * L) * (ε ^ 2 * L) := by
      calc
        _ ≤ ‖pA‖ * ‖rA‖ * ‖gε - gA‖ := T.bound _ _ _
        _ ≤ (2 * L) * (2 * L) * (ε ^ 2 * L) := by gcongr
    rw [htel]
    calc
      |T.eval (pε - pA) rε gε + T.eval pA (rε - rA) gε +
          T.eval pA rA (gε - gA)| ≤
        |T.eval (pε - pA) rε gε| + |T.eval pA (rε - rA) gε| +
          |T.eval pA rA (gε - gA)| := by
            linarith [abs_add_le (T.eval (pε - pA) rε gε)
              (T.eval pA (rε - rA) gε),
              abs_add_le (T.eval (pε - pA) rε gε +
                T.eval pA (rε - rA) gε) (T.eval pA rA (gε - gA))]
      _ ≤ (ε ^ 2 * L) * (3 * L) * (3 * L) +
          (2 * L) * (ε ^ 2 * L) * (3 * L) +
          (2 * L) * (2 * L) * (ε ^ 2 * L) := by
            exact add_le_add (add_le_add hfirst hsecond) hthird
      _ = 19 * L ^ 3 * ε ^ 2 := by ring
  have happ : T.eval pA rA gA =
      T.eval p₀ r₀ g₀ + ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁ +
        ε ^ 2 * (T.eval p₁ r₁ g₀ + T.eval p₁ r₀ g₁ +
          T.eval p₀ r₁ g₁ + ε * T.eval p₁ r₁ g₁) := by
    dsimp [pA, rA, gA, localCoefficient]
    simp only [T.map_add_left, T.map_add_middle, T.map_add_right,
      T.map_smul_left, T.map_smul_middle, T.map_smul_right]
    ring
  have happrox : |T.eval pA rA gA -
      ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁| ≤
      4 * L ^ 3 * ε ^ 2 := by
    rw [happ, hzero, zero_add, add_sub_cancel_left]
    rw [abs_mul]
    have hsum : |T.eval p₁ r₁ g₀ + T.eval p₁ r₀ g₁ +
        T.eval p₀ r₁ g₁ + ε * T.eval p₁ r₁ g₁| ≤ 4 * L ^ 3 := by
      have h1 : |T.eval p₁ r₁ g₀| ≤ L * L * L := by
        exact (T.bound _ _ _).trans (by gcongr)
      have h2 : |T.eval p₁ r₀ g₁| ≤ L * L * L := by
        exact (T.bound _ _ _).trans (by gcongr)
      have h3 : |T.eval p₀ r₁ g₁| ≤ L * L * L := by
        exact (T.bound _ _ _).trans (by gcongr)
      have h4 : |T.eval p₁ r₁ g₁| ≤ L * L * L := by
        exact (T.bound _ _ _).trans (by gcongr)
      calc
        _ ≤ |T.eval p₁ r₁ g₀| + |T.eval p₁ r₀ g₁| +
            |T.eval p₀ r₁ g₁| + |ε * T.eval p₁ r₁ g₁| := by
              linarith [abs_add_le (T.eval p₁ r₁ g₀) (T.eval p₁ r₀ g₁),
                abs_add_le (T.eval p₁ r₁ g₀ + T.eval p₁ r₀ g₁)
                  (T.eval p₀ r₁ g₁),
                abs_add_le (T.eval p₁ r₁ g₀ + T.eval p₁ r₀ g₁ +
                  T.eval p₀ r₁ g₁) (ε * T.eval p₁ r₁ g₁)]
        _ ≤ L * L * L + L * L * L + L * L * L + 1 * (L * L * L) := by
          rw [abs_mul, hεabs]
          exact add_le_add (add_le_add (add_le_add h1 h2) h3)
            (mul_le_mul hε1 h4 (abs_nonneg _) (by norm_num))
        _ = 4 * L ^ 3 := by ring
    rw [abs_of_nonneg (sq_nonneg ε)]
    nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)]
  have hdecomp : T.eval pε rε gε -
      ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁ =
      (T.eval pε rε gε - T.eval pA rA gA) +
        (T.eval pA rA gA - ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁) := by
    ring
  rw [hdecomp]
  calc
    |(T.eval pε rε gε - T.eval pA rA gA) +
        (T.eval pA rA gA - ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁)| ≤
        |T.eval pε rε gε - T.eval pA rA gA| +
          |T.eval pA rA gA - ε * localCoefficient T p₀ p₁ r₀ r₁ g₀ g₁| := by
            exact abs_add_le _ _
    _ ≤ 19 * L ^ 3 * ε ^ 2 + 4 * L ^ 3 * ε ^ 2 := add_le_add hactual happrox
    _ = 23 * L ^ 3 * ε ^ 2 := by ring

end PerturbativeMemory
end Renewal
