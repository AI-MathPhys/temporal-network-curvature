import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Random-graph transfer lemmas

Small measure-theoretic results used to pass from annealed estimates to
statements holding for most sampled hypergraphs.
-/

open MeasureTheory Set

namespace Renewal.RandomGraphTransfer

/-- Annealed-to-quenched conversion by Markov's inequality.

If the conditional failure probability `failure` has annealed mean at most
`epsilon`, then, for every `delta` in `(0,1)`, at most a `delta` fraction of
environments have conditional failure probability larger than
`epsilon / delta`.  This is Corollary `cor:quenched` in the manuscript. -/
theorem annealed_to_quenched
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (failure : Omega -> Real) (epsilon delta : Real)
    (hFailure : Integrable failure mu)
    (hFailureNonneg : 0 ≤ᵐ[mu] failure)
    (hEpsilon : 0 <= epsilon)
    (hMean : (∫ omega, failure omega ∂mu) <= epsilon)
    (hDeltaPos : 0 < delta) (_hDeltaOne : delta < 1) :
    mu.real {omega | epsilon / delta < failure omega} <= delta := by
  have hDeltaNe : delta ≠ 0 := hDeltaPos.ne'
  rcases hEpsilon.eq_or_lt with rfl | hEpsilonPos
  · have hIntegralNonneg : 0 <= ∫ omega, failure omega ∂mu :=
      integral_nonneg_of_ae hFailureNonneg
    have hIntegral : (∫ omega, failure omega ∂mu) = 0 :=
      le_antisymm hMean hIntegralNonneg
    have hFailureZero : failure =ᵐ[mu] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hFailureNonneg hFailure).mp hIntegral
    have hNull : mu {omega | 0 < failure omega} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hFailureZero] with omega homega
      simp [homega]
    have hRealNull : mu.real {omega | 0 < failure omega} = 0 := by
      simp [measureReal_def, hNull]
    rw [zero_div, hRealNull]
    exact hDeltaPos.le
  · have hMarkov := mul_meas_ge_le_integral_of_nonneg hFailureNonneg hFailure
      (epsilon / delta)
    have hProduct :
        (epsilon / delta) * mu.real {omega | epsilon / delta <= failure omega} <=
          epsilon :=
      hMarkov.trans hMean
    have hRatioPos : 0 < epsilon / delta := div_pos hEpsilonPos hDeltaPos
    have hLarge :
        mu.real {omega | epsilon / delta <= failure omega} <= delta := by
      have hm : mu.real {omega | epsilon / delta <= failure omega} <=
          epsilon / (epsilon / delta) := by
        apply (le_div_iff₀ hRatioPos).2
        simpa [mul_comm] using hProduct
      calc
        mu.real {omega | epsilon / delta <= failure omega} <=
            epsilon / (epsilon / delta) := hm
        _ = delta := by field_simp [hDeltaNe, hEpsilonPos.ne']
    apply (measureReal_mono ?_).trans hLarge
    intro omega homega
    exact (show epsilon / delta < failure omega from homega).le

end Renewal.RandomGraphTransfer
