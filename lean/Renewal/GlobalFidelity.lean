import Renewal.Fidelity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global fidelity from a logarithmic hazard horizon

This file contains the deterministic tail argument used to pass from a
finite-horizon survival estimate to a global Kolmogorov--Smirnov estimate.
It also records the regular-configuration exponent arithmetic.
-/

namespace Renewal

open Filter Set

/-- First nonnegative time at which the cumulative hazard reaches
`2 * log d`. -/
noncomputable def logarithmicHazardHorizon (H : ℝ → ℝ) (d : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ 2 * Real.log (d : ℝ) ≤ H t}

theorem logarithmicHazardHorizon_mem
    (H : ℝ → ℝ) (d : ℕ) (hHContinuous : Continuous H)
    (hHtop : Tendsto H atTop atTop) :
    0 ≤ logarithmicHazardHorizon H d ∧
      2 * Real.log (d : ℝ) ≤ H (logarithmicHazardHorizon H d) := by
  let S := {t : ℝ | 0 ≤ t ∧ 2 * Real.log (d : ℝ) ≤ H t}
  have hSClosed : IsClosed S :=
    isClosed_Ici.inter (isClosed_Ici.preimage hHContinuous)
  have hSNonempty : S.Nonempty := by
    obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.1 hHtop) (2 * Real.log (d : ℝ))
    refine ⟨max 0 b, le_max_left _ _, ?_⟩
    exact hb _ (le_max_right _ _)
  have hSBdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  exact hSClosed.csInf_mem hSNonempty hSBdd

theorem target_at_logarithmicHazardHorizon
    (H target : ℝ → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hHContinuous : Continuous H) (hHtop : Tendsto H atTop atTop)
    (hTarget : ∀ t, target t = Real.exp (-H t)) :
    target (logarithmicHazardHorizon H d) ≤ 1 / (d : ℝ) ^ 2 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  have hhit := (logarithmicHazardHorizon_mem H d hHContinuous hHtop).2
  rw [hTarget]
  have hexp : Real.exp (-H (logarithmicHazardHorizon H d)) ≤
      Real.exp (-(2 * Real.log (d : ℝ))) := by
    exact Real.exp_le_exp.mpr (neg_le_neg hhit)
  calc
    Real.exp (-H (logarithmicHazardHorizon H d))
        ≤ Real.exp (-(2 * Real.log (d : ℝ))) := hexp
    _ = 1 / (d : ℝ) ^ 2 := by
      rw [show -(2 * Real.log (d : ℝ)) =
          -Real.log (d : ℝ) + -Real.log (d : ℝ) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hdpos]
      field_simp

/-- Global KS bound obtained by splitting at the logarithmic cumulative-
hazard horizon.  The final conjunct is the explicit constant form of the
manuscript's `O(d⁻¹)` consequence. -/
theorem global_random_fidelity
    (H effective target epsilon zeta : ℝ → ℝ) (Cstar K : ℝ) (d : ℕ)
    (hd : 1 ≤ d)
    (hHContinuous : Continuous H) (hHtop : Tendsto H atTop atTop)
    (hTarget : ∀ t, target t = Real.exp (-H t))
    (hEffectiveNonneg : ∀ t, 0 ≤ effective t)
    (hTargetNonneg : ∀ t, 0 ≤ target t)
    (hEffectiveAnti : Antitone effective) (hTargetAnti : Antitone target)
    (hFinite : ∀ t, 0 ≤ t → t ≤ logarithmicHazardHorizon H d →
      |effective t - target t| ≤ Cstar / d +
        epsilon (logarithmicHazardHorizon H d) +
        zeta (logarithmicHazardHorizon H d))
    (hRate : epsilon (logarithmicHazardHorizon H d) +
        zeta (logarithmicHazardHorizon H d) ≤ K / d) :
    survivalKSDistance effective target ≤
        (Cstar + 2) / d + epsilon (logarithmicHazardHorizon H d) +
          zeta (logarithmicHazardHorizon H d) ∧
      survivalKSDistance effective target ≤ (Cstar + 2 + K) / d := by
  let T := logarithmicHazardHorizon H d
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := zero_lt_one.trans_le hdreal
  have hTnonneg : 0 ≤ T :=
    (logarithmicHazardHorizon_mem H d hHContinuous hHtop).1
  have htargetT : target T ≤ 1 / (d : ℝ) ^ 2 :=
    target_at_logarithmicHazardHorizon H target d hd hHContinuous hHtop hTarget
  have hinvSq : 2 / (d : ℝ) ^ 2 ≤ 2 / d := by
    have hdSq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) hdpos hdSq
  have hglobal : survivalKSDistance effective target ≤
      (Cstar + 2) / d + epsilon T + zeta T := by
    apply survivalKSDistance_le_of_forall
    intro t ht
    by_cases htT : t ≤ T
    · have h := hFinite t ht htT
      calc
        |effective t - target t| ≤ Cstar / d + epsilon T + zeta T := h
        _ ≤ (Cstar + 2) / d + epsilon T + zeta T := by
          have : Cstar / (d : ℝ) ≤ (Cstar + 2) / d := by
            exact div_le_div_of_nonneg_right (by linarith) hdpos.le
          linarith
    · have hTt : T ≤ t := le_of_not_ge htT
      have heffTail : effective t ≤ effective T := hEffectiveAnti hTt
      have htargetTail : target t ≤ target T := hTargetAnti hTt
      have hfiniteT := hFinite T hTnonneg le_rfl
      have heffT : effective T ≤ |effective T - target T| + target T := by
        linarith [le_abs_self (effective T - target T)]
      have habs : |effective t - target t| ≤ effective t + target t := by
        exact abs_sub_le_iff.mpr ⟨by linarith [hEffectiveNonneg t, hTargetNonneg t],
          by linarith [hEffectiveNonneg t, hTargetNonneg t]⟩
      calc
        |effective t - target t| ≤ effective t + target t := habs
        _ ≤ effective T + target T := add_le_add heffTail htargetTail
        _ ≤ |effective T - target T| + 2 * target T := by linarith
        _ ≤ (Cstar / d + epsilon T + zeta T) + 2 * (1 / (d : ℝ) ^ 2) :=
          add_le_add hfiniteT (mul_le_mul_of_nonneg_left htargetT (by norm_num))
        _ ≤ (Cstar + 2) / d + epsilon T + zeta T := by
          rw [show 2 * (1 / (d : ℝ) ^ 2) = 2 / (d : ℝ) ^ 2 by ring]
          have hC : Cstar / (d : ℝ) + 2 / d = (Cstar + 2) / d := by ring
          linarith
  refine ⟨hglobal, hglobal.trans ?_⟩
  calc
    (Cstar + 2) / d + epsilon T + zeta T
        = (Cstar + 2) / d + (epsilon T + zeta T) := by ring
    _ ≤ (Cstar + 2) / d + K / d := by gcongr
    _ = (Cstar + 2 + K) / d := by ring

/-- A hazard floor after `t₀` gives linear cumulative-hazard growth. -/
theorem cumulativeHazard_growth_of_floor
    (H hazard : ℝ → ℝ) (t₀ hminus : ℝ)
    (hHContinuous : Continuous H)
    (hHDeriv : ∀ t, HasDerivAt H (hazard t) t)
    (hfloor : ∀ t, t₀ < t → hminus ≤ hazard t) :
    ∀ t, t₀ ≤ t → H t₀ + hminus * (t - t₀) ≤ H t := by
  intro t ht
  have hgrowth := convex_Ici t₀ |>.mul_sub_le_image_sub_of_le_deriv
    hHContinuous.continuousOn
    (fun x _ ↦ (hHDeriv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hHDeriv x).deriv]
      exact hfloor x (by simpa only [interior_Ici, mem_Ioi] using hx))
    t₀ (mem_Ici.mpr le_rfl) t (mem_Ici.mpr ht) ht
  linarith

/-- Exact regular-configuration scaling at the logarithmic horizon.  The
constant `C₀ * exp (2 γ₁ t₀)` is the manuscript's horizon-independent `C`.
The last two conjuncts are the explicit `O(d⁻¹)` and `o(d⁻¹)` substitutions. -/
theorem regular_configuration_scaling
    (H hazard epsilon : ℝ → ℝ) (t₀ hminus C₀ gamma₁ N K : ℝ) (d : ℕ)
    (hd : 1 ≤ d) (ht₀ : 0 ≤ t₀) (hminusPos : 0 < hminus) (hC₀ : 0 ≤ C₀)
    (hgamma : 0 ≤ gamma₁) (hN : 0 < N) (hHt₀ : 0 ≤ H t₀)
    (hHContinuous : Continuous H) (hHtop : Tendsto H atTop atTop)
    (hHDeriv : ∀ t, HasDerivAt H (hazard t) t)
    (hfloor : ∀ t, t₀ < t → hminus ≤ hazard t)
    (hgeometry : ∀ T, 0 ≤ T →
      epsilon T ≤ C₀ * (d : ℝ) ^ 2 * Real.exp (2 * gamma₁ * T) / N)
    (hRateRegime : (d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N ≤ K) :
    logarithmicHazardHorizon H d ≤ t₀ + 2 * Real.log (d : ℝ) / hminus ∧
      epsilon (logarithmicHazardHorizon H d) ≤
        (C₀ * Real.exp (2 * gamma₁ * t₀)) *
          (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N ∧
      epsilon (logarithmicHazardHorizon H d) ≤
        (C₀ * Real.exp (2 * gamma₁ * t₀) * K) / d ∧
      (∀ eta, 0 < eta →
        (d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N ≤ eta →
        epsilon (logarithmicHazardHorizon H d) ≤
          (C₀ * Real.exp (2 * gamma₁ * t₀) * eta) / d) := by
  let T := logarithmicHazardHorizon H d
  let U := t₀ + 2 * Real.log (d : ℝ) / hminus
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := zero_lt_one.trans_le hdreal
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdreal
  have ht₀U : t₀ ≤ U := by
    dsimp [U]
    have : 0 ≤ 2 * Real.log (d : ℝ) / hminus :=
      div_nonneg (mul_nonneg (by norm_num) hlog) hminusPos.le
    linarith
  have hHU : 2 * Real.log (d : ℝ) ≤ H U := by
    have hgrowth := cumulativeHazard_growth_of_floor H hazard t₀ hminus
      hHContinuous hHDeriv hfloor U ht₀U
    dsimp [U] at hgrowth
    have hcancel : hminus * (2 * Real.log (d : ℝ) / hminus) =
        2 * Real.log (d : ℝ) := by field_simp
    have hdiff : t₀ + 2 * Real.log (d : ℝ) / hminus - t₀ =
        2 * Real.log (d : ℝ) / hminus := by ring
    rw [hdiff, hcancel] at hgrowth
    linarith
  have hUnonneg : 0 ≤ U := ht₀.trans ht₀U
  have hsetBdd : BddBelow
      {t : ℝ | 0 ≤ t ∧ 2 * Real.log (d : ℝ) ≤ H t} :=
    ⟨0, fun _ ht ↦ ht.1⟩
  have hTU : T ≤ U := by
    apply csInf_le hsetBdd
    exact ⟨hUnonneg, hHU⟩
  have hTnonneg : 0 ≤ T :=
    (logarithmicHazardHorizon_mem H d hHContinuous hHtop).1
  have hexpTU : Real.exp (2 * gamma₁ * T) ≤
      Real.exp (2 * gamma₁ * U) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hTU (mul_nonneg (by norm_num) hgamma)
  have hexpU : Real.exp (2 * gamma₁ * U) =
      Real.exp (2 * gamma₁ * t₀) *
        (d : ℝ) ^ (4 * gamma₁ / hminus) := by
    rw [Real.rpow_def_of_pos hdpos, ← Real.exp_add]
    congr 1
    dsimp [U]
    ring
  have hgeometryScaled : epsilon T ≤
      (C₀ * Real.exp (2 * gamma₁ * t₀)) *
        (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N := by
    have hbase := hgeometry T hTnonneg
    have hfactor : 0 ≤ C₀ * (d : ℝ) ^ 2 :=
      mul_nonneg hC₀ (sq_nonneg _)
    have hscaled : C₀ * (d : ℝ) ^ 2 * Real.exp (2 * gamma₁ * T) / N ≤
        C₀ * (d : ℝ) ^ 2 * Real.exp (2 * gamma₁ * U) / N := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexpTU hfactor) hN.le
    refine hbase.trans (hscaled.trans_eq ?_)
    rw [hexpU, Real.rpow_add hdpos, Real.rpow_two]
    ring
  have hpowerShift :
      (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N =
        ((d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N) / d := by
    have hpow : (d : ℝ) ^ (3 + 4 * gamma₁ / hminus) =
        (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) * d := by
      calc
        (d : ℝ) ^ (3 + 4 * gamma₁ / hminus) =
            (d : ℝ) ^ ((2 + 4 * gamma₁ / hminus) + 1) := by
              congr 1
              ring
        _ = (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) * (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add hdpos _ _
        _ = (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) * d := by
          rw [Real.rpow_one]
    rw [hpow]
    field_simp
  have hconstantNonneg : 0 ≤ C₀ * Real.exp (2 * gamma₁ * t₀) :=
    mul_nonneg hC₀ (Real.exp_pos _).le
  have hrate : epsilon T ≤
      (C₀ * Real.exp (2 * gamma₁ * t₀) * K) / d := by
    calc
      epsilon T ≤ (C₀ * Real.exp (2 * gamma₁ * t₀)) *
          (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N := hgeometryScaled
      _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
          ((d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N) / d := by
        calc
          _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
              ((d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N) := by ring
          _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
              (((d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N) / d) := by
                rw [hpowerShift]
          _ = _ := by ring
      _ ≤ (C₀ * Real.exp (2 * gamma₁ * t₀)) * K / d := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRateRegime hconstantNonneg) hdpos.le
      _ = (C₀ * Real.exp (2 * gamma₁ * t₀) * K) / d := by ring
  refine ⟨hTU, hgeometryScaled, hrate, ?_⟩
  intro eta _heta hsmall
  calc
    epsilon T ≤ (C₀ * Real.exp (2 * gamma₁ * t₀)) *
        (d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N := hgeometryScaled
    _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
        ((d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N) / d := by
      calc
        _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
            ((d : ℝ) ^ (2 + 4 * gamma₁ / hminus) / N) := by ring
        _ = (C₀ * Real.exp (2 * gamma₁ * t₀)) *
            (((d : ℝ) ^ (3 + 4 * gamma₁ / hminus) / N) / d) := by
              rw [hpowerShift]
        _ = _ := by ring
    _ ≤ (C₀ * Real.exp (2 * gamma₁ * t₀)) * eta / d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall hconstantNonneg) hdpos.le
    _ = (C₀ * Real.exp (2 * gamma₁ * t₀) * eta) / d := by ring

end Renewal
