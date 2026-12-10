import Mathlib
import Renewal.Foundations
import Renewal.Certificates.K2

open MeasureTheory

namespace Renewal.Interfaces

/-!
This file is the explicit analytic interface layer.  No result below is marked
as an internally completed proof.  Each class records the exact theorem that a
future Lean development of PDMPs, nonlinear age PDEs,
infinite-volume graphical processes, or path-space LDPs must supply.  The
finite algebraic modules import none of these assumptions.
-/

/-- Generic interface for the killed-cavity Feynman--Kac theorem. Concrete
supplied-law instances can now be obtained from `Renewal.Cavity`; this class is
retained for compatibility with downstream abstract developments. -/
class CavityFeynmanKac (Ω : Type*) [MeasurableSpace Ω] where
  effectiveSurvival : ℝ → ℝ
  targetSurvival : ℝ → ℝ
  fluctuation : ℝ → Ω → ℝ
  law : Measure Ω
  formula : ∀ t,
    effectiveSurvival t = targetSurvival t * ∫ ω, Real.exp (- fluctuation t ω) ∂law

/-- Generic interface for the full `O(d_eff⁻¹)` fidelity theorem. Concrete
supplied-law instances can now be obtained from `Renewal.Fidelity`; this class
is retained for compatibility with downstream abstract developments. -/
class FidelityRateInterface where
  effectiveSurvival : ℝ → ℝ
  targetSurvival : ℝ → ℝ
  deff : ℝ
  constant : ℝ
  deff_pos : 0 < deff
  bound : ∀ t, |effectiveSurvival t - targetSurvival t| ≤ constant / deff

/-- Interface for the nonlinear age-PDE semigroup and its global contraction. -/
class AgePDEContraction (State : Type*) where
  distance : State → State → ℝ
  flow : ℝ → State → State
  gamma : ℝ
  gamma_pos : 0 < gamma
  contraction : ∀ t x y, 0 ≤ t →
    distance (flow t x) (flow t y) ≤ Real.exp (-gamma * t) * distance x y

/-- Interface for the exact embedded-chain covariance representation. -/
class EmbeddedChainCovariance (State : Type*) where
  kernelPower : ℕ → (State → ℝ) → State → ℝ
  inner : (State → ℝ) → (State → ℝ) → ℝ
  backwardReward : State → ℝ
  forwardReward : State → ℝ
  covariance : ℕ → ℝ
  formula : ∀ ℓ, 1 ≤ ℓ →
    covariance ℓ = inner backwardReward (kernelPower (ℓ - 1) forwardReward)

/-- Interface for an infinite-volume extremal-phase construction. -/
class ExtremalPhases (State : Type*) where
  Law : Type*
  lowerLaw : Law
  upperLaw : Law
  leLaw : Law → Law → Prop
  sandwich : ∀ μ : Law, leLaw lowerLaw μ ∧ leLaw μ upperLaw

/-- Interface for a good path-space LDP and its action functional. -/
class PathLDP (Path : Type*) where
  action : Path → ENNReal
  good : Prop
  lowerBound : Prop
  upperBound : Prop

/-- Interface for interval-arithmetic verification of the concrete K=2 files. -/
class K2IntervalVerification where
  barrier : ℝ
  lowerVerified : (Renewal.Certificates.k2Lower : ℝ) ≤ barrier
  upperVerified : barrier ≤ (Renewal.Certificates.k2Upper : ℝ)

end Renewal.Interfaces
