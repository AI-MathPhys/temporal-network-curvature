import Mathlib

/-! # K=2 certificate wrapper
Exact rational endpoints and the conditional implication from externally validated bounds. -/

namespace Renewal.Certificates

/-- Exact rational lower endpoint of the interval-certified K=2 barrier. -/
def k2Lower : ℚ := 4954970561767699 / 10^18

/-- Exact rational upper endpoint of the interval-certified K=2 barrier. -/
def k2Upper : ℚ := 5084185608104263 / 10^18

/-- The certified interval is nonempty. -/
theorem k2Lower_le_k2Upper : k2Lower ≤ k2Upper := by
  norm_num [k2Lower, k2Upper]

/-- Logical wrapper around independently verified lower and upper certificates. -/
structure BarrierCertificate (W : ℝ) : Prop where
  lower : (k2Lower : ℝ) ≤ W
  upper : W ≤ (k2Upper : ℝ)

/-- The paper's bracket follows immediately from the two certificate checks. -/
theorem k2_barrier_bracket {W : ℝ} (h : BarrierCertificate W) :
    (k2Lower : ℝ) ≤ W ∧ W ≤ (k2Upper : ℝ) := ⟨h.lower, h.upper⟩

end Renewal.Certificates
