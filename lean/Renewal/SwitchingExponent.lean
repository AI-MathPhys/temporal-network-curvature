import Renewal.BirthDeathHitting
import Renewal.BirthDeathPotential
import Renewal.BirthDeath
import Renewal.Memory
import Renewal.StationaryLDP
import Renewal.FiniteCTMC

/-!
# Finite maximum-term bounds for switching exponents

These lemmas make the finite Laplace-principle step explicit.  They do not
assume a path-space large-deviation principle: once every summand has the
claimed exponential upper scale and one summand has the matching lower scale,
the logarithm of the finite hitting-time sum has the same scale.
-/

open Filter Topology
open scoped BigOperators

namespace Renewal.SwitchingExponent

open Renewal.CollectivePotential

/-- On the physical interior, the derivative of the collective
quasipotential is the logarithm of the equilibrium curve divided by the
driving rate. -/
theorem hasDerivAt_collectiveQuasipotential
    (r a : ℝ) (m : ℕ) (x : ℝ) (ha : 0 < a)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (collectiveQuasipotential r a m)
      (collectiveLogEquilibriumCurve m a x - Real.log r) x := by
  have hxne : x ≠ 0 := hx0.ne'
  have honene : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hax : 1 + a * x ≠ 0 := (by positivity : 0 < 1 + a * x).ne'
  have hone : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have hself : HasDerivAt (fun y : ℝ => y * Real.log y)
      (Real.log x + 1) x := by
    convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hxne) using 1
    simp [id_eq, hxne]
  have hcomplement : HasDerivAt
      (fun y : ℝ => (1 - y) * Real.log (1 - y))
      (-Real.log (1 - x) - 1) x := by
    convert hone.mul (hone.log honene) using 1
    field_simp [honene]
    ring
  have hlinear : HasDerivAt (fun y : ℝ => y * Real.log r) (Real.log r) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log r)
  have haffine : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a |>.const_add 1
  have hinteraction : HasDerivAt
      (fun y : ℝ => ((m - 1 : ℕ) : ℝ) / a *
        ((1 + a * y) * Real.log (1 + a * y) - (1 + a * y) + 1))
      (((m - 1 : ℕ) : ℝ) * Real.log (1 + a * x)) x := by
    have hinner : HasDerivAt
        (fun y : ℝ => (1 + a * y) * Real.log (1 + a * y) -
          (1 + a * y) + 1)
        (a * Real.log (1 + a * x)) x := by
      have hraw := ((haffine.mul (haffine.log hax)).sub haffine).const_add 1
      convert hraw using 1
      · funext y
        simp only [Pi.mul_apply, Pi.sub_apply]
        ring
      · field_simp [hax]
        ring
    convert hinner.const_mul (((m - 1 : ℕ) : ℝ) / a) using 1
    field_simp [ha.ne']
  rw [show collectiveQuasipotential r a m = fun y : ℝ =>
      y * Real.log y + (1 - y) * Real.log (1 - y) - y * Real.log r -
        ((m - 1 : ℕ) : ℝ) / a *
          ((1 + a * y) * Real.log (1 + a * y) - (1 + a * y) + 1) by
    funext y
    exact collectiveQuasipotential_closed r a m y ha.ne']
  convert ((hself.add hcomplement).sub hlinear).sub hinteraction using 1
  simp [collectiveLogEquilibriumCurve]
  ring

/-- The stable--unstable--stable sign pattern of the collective drift gives
exactly the well and saddle extrema of the quasipotential used in the two
hitting-time estimates. -/
theorem collectiveQuasipotential_extrema_of_drift_pattern
    (mu r a : ℝ) (m : ℕ) (x₁ x₂ x₃ : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hx₁0 : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (hx₃1 : x₃ < 1)
    (hleft : ∀ x ∈ Set.Ioo 0 x₁, 0 < collectiveDrift m mu r a x)
    (hlow : ∀ x ∈ Set.Ioo x₁ x₂, collectiveDrift m mu r a x < 0)
    (hhigh : ∀ x ∈ Set.Ioo x₂ x₃, 0 < collectiveDrift m mu r a x)
    (hright : ∀ x ∈ Set.Ioo x₃ 1, collectiveDrift m mu r a x < 0) :
    IsMinOn (collectiveQuasipotential r a m) (Set.Icc 0 x₂) x₁ ∧
      IsMaxOn (collectiveQuasipotential r a m) (Set.Icc x₁ x₂) x₂ ∧
      IsMinOn (collectiveQuasipotential r a m) (Set.Icc x₂ 1) x₃ ∧
      IsMaxOn (collectiveQuasipotential r a m) (Set.Icc x₂ x₃) x₂ ∧
      collectiveQuasipotential r a m x₁ < collectiveQuasipotential r a m x₂ ∧
      collectiveQuasipotential r a m x₃ < collectiveQuasipotential r a m x₂ := by
  let V := collectiveQuasipotential r a m
  have hcontinuous : Continuous V := by
    simpa [V] using continuous_collectiveQuasipotential r a m ha.ne'
  have hderiv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      deriv V x = collectiveLogEquilibriumCurve m a x - Real.log r := by
    simpa [V] using (hasDerivAt_collectiveQuasipotential r a m x ha hx0 hx1).deriv
  have hderiv_neg (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
      (hd : 0 < collectiveDrift m mu r a x) : deriv V x < 0 := by
    rw [hderiv x hx0 hx1]
    have hcurvePos := collectiveEquilibriumCurve_pos m a x ha.le hx0 hx1
    have hcurveLt := (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx1).1.mp hd
    have hlogLt := Real.strictMonoOn_log hcurvePos hr hcurveLt
    rw [log_collectiveEquilibriumCurve m a x hx0 hx1 (by positivity)] at hlogLt
    exact sub_neg.mpr hlogLt
  have hderiv_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
      (hd : collectiveDrift m mu r a x < 0) : 0 < deriv V x := by
    rw [hderiv x hx0 hx1]
    have hcurvePos := collectiveEquilibriumCurve_pos m a x ha.le hx0 hx1
    have hcurveGt := (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx1).2.mp hd
    have hlogLt := Real.strictMonoOn_log hr hcurvePos hcurveGt
    rw [log_collectiveEquilibriumCurve m a x hx0 hx1 (by positivity)] at hlogLt
    exact sub_pos.mpr hlogLt
  have hdiff (u v : ℝ) (hu0 : 0 ≤ u) (hv1 : v ≤ 1) :
      DifferentiableOn ℝ V (Set.Ioo u v) := by
    intro x hx
    exact (hasDerivAt_collectiveQuasipotential r a m x ha
      (hu0.trans_lt hx.1) (hx.2.trans_le hv1)).differentiableAt.differentiableWithinAt
  have hnegLeft : ∀ x ∈ Set.Ioo 0 x₁, deriv V x ≤ 0 := by
    intro x hx
    exact (hderiv_neg x hx.1 (hx.2.trans (hx₁₂.trans (hx₂₃.trans hx₃1)))
      (hleft x hx)).le
  have hposLow : ∀ x ∈ Set.Ioo x₁ x₂, 0 ≤ deriv V x := by
    intro x hx
    exact (hderiv_pos x (hx₁0.trans hx.1) (hx.2.trans (hx₂₃.trans hx₃1))
      (hlow x hx)).le
  have hnegHigh : ∀ x ∈ Set.Ioo x₂ x₃, deriv V x ≤ 0 := by
    intro x hx
    exact (hderiv_neg x (hx₁0.trans (hx₁₂.trans hx.1)) (hx.2.trans hx₃1)
      (hhigh x hx)).le
  have hposRight : ∀ x ∈ Set.Ioo x₃ 1, 0 ≤ deriv V x := by
    intro x hx
    exact (hderiv_pos x (hx₁0.trans (hx₁₂.trans (hx₂₃.trans hx.1))) hx.2
      (hright x hx)).le
  have hminLow : IsMinOn V (Set.Icc 0 x₂) x₁ :=
    isMinOn_Icc_of_deriv hcontinuous.continuousAt hcontinuous.continuousAt
      hcontinuous.continuousAt (hdiff 0 x₁ le_rfl ((hx₁₂.le.trans hx₂₃.le).trans hx₃1.le))
      (hdiff x₁ x₂ hx₁0.le (hx₂₃.le.trans hx₃1.le)) hnegLeft hposLow
  have hmonoLow : MonotoneOn V (Set.Icc x₁ x₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂) hcontinuous.continuousOn
      (by
        intro x hx
        simp only [interior_Icc] at hx
        simpa only [interior_Icc] using
          (hdiff x₁ x₂ hx₁0.le (hx₂₃.le.trans hx₃1.le)) x hx)
      (by
        intro x hx
        simpa only [interior_Icc] using hposLow x (by simpa only [interior_Icc] using hx))
  have hminHigh : IsMinOn V (Set.Icc x₂ 1) x₃ :=
    isMinOn_Icc_of_deriv hcontinuous.continuousAt hcontinuous.continuousAt
      hcontinuous.continuousAt
      (hdiff x₂ x₃ (hx₁0.le.trans hx₁₂.le) hx₃1.le)
      (hdiff x₃ 1 ((hx₁0.le.trans hx₁₂.le).trans hx₂₃.le) le_rfl)
      hnegHigh hposRight
  have hantiHigh : AntitoneOn V (Set.Icc x₂ x₃) :=
    antitoneOn_of_deriv_nonpos (convex_Icc x₂ x₃) hcontinuous.continuousOn
      (by
        intro x hx
        simp only [interior_Icc] at hx
        simpa only [interior_Icc] using
          (hdiff x₂ x₃ (hx₁0.le.trans hx₁₂.le) hx₃1.le) x hx)
      (by
        intro x hx
        simpa only [interior_Icc] using hnegHigh x (by simpa only [interior_Icc] using hx))
  have hstrictMonoLow : StrictMonoOn V (Set.Icc x₁ x₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂) hcontinuous.continuousOn
      (by
        intro x hx
        simp only [interior_Icc] at hx
        exact hderiv_pos x (hx₁0.trans hx.1) (hx.2.trans (hx₂₃.trans hx₃1))
          (hlow x hx))
  have hstrictAntiHigh : StrictAntiOn V (Set.Icc x₂ x₃) :=
    strictAntiOn_of_deriv_neg (convex_Icc x₂ x₃) hcontinuous.continuousOn
      (by
        intro x hx
        simp only [interior_Icc] at hx
        exact hderiv_neg x (hx₁0.trans (hx₁₂.trans hx.1)) (hx.2.trans hx₃1)
          (hhigh x hx))
  refine ⟨hminLow, ?_, hminHigh, ?_, ?_, ?_⟩
  · intro x hx
    exact hmonoLow hx ⟨hx₁₂.le, le_rfl⟩ hx.2
  · intro x hx
    exact hantiHigh ⟨le_rfl, hx₂₃.le⟩ hx hx.1
  · exact hstrictMonoLow ⟨le_rfl, hx₁₂.le⟩ ⟨hx₁₂.le, le_rfl⟩ hx₁₂
  · exact hstrictAntiHigh ⟨le_rfl, hx₂₃.le⟩ ⟨hx₂₃.le, le_rfl⟩ hx₂₃

/-- Every rate strictly between the two spinodal rates has three ordered
equilibria with the precise global interval extrema required by the finite
switching calculation. -/
theorem collective_bistable_quasipotential_geometry
    (m : ℕ) (mu a r : ℝ) (hm : 3 ≤ m) (hmu : 0 < mu) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hrMinus : spinodalRateMinus m a < r)
    (hrPlus : r < spinodalRatePlus m a) :
    ∃ x₁ x₂ x₃,
      collectiveEquilibriumCurve m a x₁ = r ∧
      collectiveEquilibriumCurve m a x₂ = r ∧
      collectiveEquilibriumCurve m a x₃ = r ∧
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
      IsMinOn (collectiveQuasipotential r a m) (Set.Icc 0 x₂) x₁ ∧
      IsMaxOn (collectiveQuasipotential r a m) (Set.Icc x₁ x₂) x₂ ∧
      IsMinOn (collectiveQuasipotential r a m) (Set.Icc x₂ 1) x₃ ∧
      IsMaxOn (collectiveQuasipotential r a m) (Set.Icc x₂ x₃) x₂ ∧
      collectiveQuasipotential r a m x₁ < collectiveQuasipotential r a m x₂ ∧
      collectiveQuasipotential r a m x₃ < collectiveQuasipotential r a m x₂ := by
  obtain ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hstable₁, hunstable₂, hstable₃⟩ :=
    collective_three_equilibria_stability m mu a r hm hmu ha hdisc hrMinus hrPlus
  let xm := spinodalPointMinus (m : ℝ) a
  let xp := spinodalPointPlus (m : ℝ) a
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hspin := spinodal_points_are_ordered_unit_roots (m : ℝ) a hmReal ha hdisc
  have hx₁0 : 0 < x₁ := hstable₁.1
  have hx₁₂ : x₁ < x₂ := hstable₁.2.1.trans hunstable₂.1
  have hx₂₃ : x₂ < x₃ := hunstable₂.2.1.trans hstable₃.1
  have hx₃1 : x₃ < 1 := hstable₃.2.1
  have hrates := spinodalRates_eq_exp m a hm ha hdisc
  have hr : 0 < r := by
    have : 0 < spinodalRateMinus m a := by
      rw [hrates.1]
      exact Real.exp_pos _
    exact this.trans hrMinus
  have hxmDrift : collectiveDrift m mu r a xm < 0 := by
    apply (collectiveDrift_sign_iff m mu r a xm hmu ha.le
      (by simpa [xm] using hspin.2.2.1)
      (by simpa [xm] using hspin.2.2.2.1.trans hspin.2.2.2.2)).2.mpr
    simpa [xm, spinodalRatePlus] using hrPlus
  have hxpDrift : 0 < collectiveDrift m mu r a xp := by
    apply (collectiveDrift_sign_iff m mu r a xp hmu ha.le
      (by simpa [xp] using hspin.2.2.1.trans hspin.2.2.2.1)
      (by simpa [xp] using hspin.2.2.2.2)).1.mpr
    simpa [xp, spinodalRateMinus] using hrMinus
  have hleft : ∀ x ∈ Set.Ioo 0 x₁, 0 < collectiveDrift m mu r a x :=
    hstable₁.2.2.1
  have hlow : ∀ x ∈ Set.Ioo x₁ x₂, collectiveDrift m mu r a x < 0 := by
    intro x hx
    by_cases heq : x = xm
    · simpa [heq] using hxmDrift
    by_cases hlt : x < xm
    · exact hstable₁.2.2.2 x ⟨hx.1, hlt⟩
    · have hgt : xm < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      exact hunstable₂.2.2.1 x ⟨hgt, hx.2⟩
  have hhigh : ∀ x ∈ Set.Ioo x₂ x₃, 0 < collectiveDrift m mu r a x := by
    intro x hx
    by_cases heq : x = xp
    · simpa [heq] using hxpDrift
    by_cases hlt : x < xp
    · exact hunstable₂.2.2.2 x ⟨hx.1, hlt⟩
    · have hgt : xp < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      exact hstable₃.2.2.1 x ⟨hgt, hx.2⟩
  have hright : ∀ x ∈ Set.Ioo x₃ 1, collectiveDrift m mu r a x < 0 :=
    hstable₃.2.2.2
  have hextrema := collectiveQuasipotential_extrema_of_drift_pattern
    mu r a m x₁ x₂ x₃ hmu hr ha hx₁0 hx₁₂ hx₂₃ hx₃1 hleft hlow hhigh hright
  exact ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hx₁0, hx₁₂, hx₂₃, hx₃1,
    hextrema.1, hextrema.2.1, hextrema.2.2.1, hextrema.2.2.2.1,
    hextrema.2.2.2.2.1, hextrema.2.2.2.2.2⟩

/-- Canonical upper lattice approximation.  Unlike the floor approximation,
this point lies on or to the right of its continuum target. -/
noncomputable def latticeCeilIndex (n : ℕ) (x : ℝ) : ℕ :=
  ⌈x * (n + 1 : ℝ)⌉₊

/-- Upper lattice densities converge to their continuum target. -/
theorem tendsto_latticeCeilDensity (x : ℝ) (hx0 : 0 ≤ x) :
    Tendsto (fun n : ℕ => (latticeCeilIndex n x : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x) := by
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [latticeCeilIndex] using
    (tendsto_nat_ceil_mul_div_atTop hx0).comp hcast

/-- Removing one state from a positive floor lattice approximation does not
change its limiting density. -/
theorem tendsto_latticeFloorPredDensity (x : ℝ) (hx0 : 0 < x) :
    Tendsto (fun n : ℕ =>
      ((Renewal.StationaryLDP.latticeIndex n x - 1 : ℕ) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x) := by
  have hbase := Renewal.StationaryLDP.tendsto_latticeDensity x hx0.le
  have hinv : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlimit : Tendsto (fun n : ℕ =>
      (Renewal.StationaryLDP.latticeIndex n x : ℝ) / (n + 1 : ℝ) -
        1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
    simpa using hbase.sub hinv
  apply hlimit.congr'
  have hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (Renewal.StationaryLDP.latticeIndex n x : ℝ) / (n + 1 : ℝ) :=
    hbase.eventually (Ioi_mem_nhds hx0)
  filter_upwards [hpositive] with n hn
  have hindexPos : 0 < Renewal.StationaryLDP.latticeIndex n x := by
    by_contra h
    have : Renewal.StationaryLDP.latticeIndex n x = 0 := Nat.eq_zero_of_not_pos h
    simp [this] at hn
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hindexPos.ne')]
  push_cast
  ring

/-- Adding one state to a floor lattice approximation does not change its
limiting density. -/
theorem tendsto_latticeFloorSuccDensity (x : ℝ) (hx0 : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
      ((Renewal.StationaryLDP.latticeIndex n x + 1 : ℕ) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x) := by
  have hbase := Renewal.StationaryLDP.tendsto_latticeDensity x hx0
  have hinv : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlimit : Tendsto (fun n : ℕ =>
      (Renewal.StationaryLDP.latticeIndex n x : ℝ) / (n + 1 : ℝ) +
        1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
    simpa using hbase.add hinv
  apply hlimit.congr'
  apply Filter.Eventually.of_forall
  intro n
  push_cast
  ring

/-- A restricted finite weight sum has the exponential scale of the least
potential value represented in the sum.  This is the reusable finite
Laplace-principle step needed for both the prefix and tail sums in the exact
birth--death hitting-time formulas. -/
theorem restricted_weight_sum_exponent
    (weight : ℕ → ℕ → ℝ) (states : ℕ → Finset ℕ)
    (witness : ℕ → ℕ) (potential : ℝ → ℝ)
    (minimum error : ℕ → ℝ) (limitMinimum : ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hminimum : Tendsto minimum atTop (𝓝 limitMinimum))
    (hwitnessPotential : Tendsto (fun n => potential
      ((witness n : ℝ) / (n + 1 : ℝ))) atTop (𝓝 limitMinimum))
    (hpos : ∀ n k, k ∈ states n → 0 < weight n k)
    (hwitness : ∀ n, witness n ∈ states n)
    (hpotentialLower : ∀ n k, k ∈ states n →
      minimum n ≤ potential ((k : ℝ) / (n + 1 : ℝ)))
    (happrox : ∀ n k, k ∈ states n →
      |Real.log (weight n k) / (n + 1 : ℝ) +
        potential ((k : ℝ) / (n + 1 : ℝ))| ≤ error n)
    (hcard : ∀ n, (states n).card ≤ n + 2) :
    Tendsto (fun n => Real.log (∑ k ∈ states n, weight n k) /
      (n + 1 : ℝ)) atTop (𝓝 (-limitMinimum)) := by
  let correction : ℕ → ℝ := fun n =>
    Real.log ((states n).card : ℝ) / (n + 1 : ℝ)
  have hcardPos : ∀ n, 0 < ((states n).card : ℝ) := by
    intro n
    exact_mod_cast Finset.card_pos.mpr ⟨witness n, hwitness n⟩
  have hcorrectionNonneg : ∀ n, 0 ≤ correction n := by
    intro n
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast Finset.one_le_card.mpr ⟨witness n, hwitness n⟩)) (by positivity)
  have hcorrectionUpper : ∀ n,
      correction n ≤ Real.log (n + 2 : ℝ) / (n + 1 : ℝ) := by
    intro n
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    apply Real.log_le_log (hcardPos n)
    exact_mod_cast hcard n
  have hcorrection : Tendsto correction atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      Renewal.StationaryLDP.tendsto_log_lattice_card_div
      (fun n => hcorrectionNonneg n) (fun n => hcorrectionUpper n)
  have hbounds : ∀ n,
      -potential ((witness n : ℝ) / (n + 1 : ℝ)) - error n ≤
          Real.log (∑ k ∈ states n, weight n k) / (n + 1 : ℝ) ∧
        Real.log (∑ k ∈ states n, weight n k) / (n + 1 : ℝ) ≤
          -minimum n + error n + correction n := by
    intro n
    have hfinite := Renewal.StationaryLDP.finite_log_sum_bounds
      (states n) (weight n) (n + 1 : ℝ)
      (-potential ((witness n : ℝ) / (n + 1 : ℝ)) - error n)
      (-minimum n + error n) (by positivity)
      (fun k hk => hpos n k hk)
      (by
        intro k hk
        have habs := (abs_le.mp (happrox n k hk)).2
        have hmin := hpotentialLower n k hk
        linarith)
      ⟨witness n, hwitness n, by
        have habs := (abs_le.mp (happrox n (witness n) (hwitness n))).1
        linarith⟩
    simpa [correction] using hfinite
  have hlower : Tendsto (fun n =>
      -potential ((witness n : ℝ) / (n + 1 : ℝ)) - error n)
      atTop (𝓝 (-limitMinimum)) := by
    simpa using hwitnessPotential.neg.sub herror
  have hupper : Tendsto (fun n => -minimum n + error n + correction n)
      atTop (𝓝 (-limitMinimum)) := by
    simpa using hminimum.neg.add herror |>.add hcorrection
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

/-- The exact prefix of the collective reversible weights has exponential
scale given by the minimum of the continuum quasipotential on that prefix.
The witness is the canonical lattice approximation of the supplied
minimizer. -/
theorem collective_prefix_weight_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin ≤ xmax) (hxmax1 : xmax ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin) :
    Tendsto (fun n => Real.log (BirthDeathHitting.prefixWeight
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (Renewal.StationaryLDP.latticeIndex n xmax)) / (n + 1 : ℝ))
      atTop (𝓝 (-collectiveQuasipotential r a m xmin)) := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let states : ℕ → Finset ℕ := fun n =>
    Finset.range (Renewal.StationaryLDP.latticeIndex n xmax + 1)
  let witness : ℕ → ℕ := fun n =>
    Renewal.StationaryLDP.latticeIndex n xmin
  let minimum : ℕ → ℝ := fun _ => V xmin
  let error : ℕ → ℝ := fun n => collectiveApproximationEnvelope (n + 1) a m
  have hxmax0 : 0 ≤ xmax := hxmin0.trans hxx
  have hwitnessPotential : Tendsto (fun n => V
      ((witness n : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (V xmin)) := by
    exact (Renewal.StationaryLDP.tendsto_potential_latticeDensity V
      (continuous_collectiveQuasipotential r a m ha.ne') xmin hxmin0)
  have hvalid : ∀ n k, k ∈ states n → k ≤ n + 1 := by
    intro n k hk
    have hkIndex : k ≤ Renewal.StationaryLDP.latticeIndex n xmax := by
      simpa [states] using hk
    exact hkIndex.trans
      (Renewal.StationaryLDP.latticeIndex_le n hxmax0 hxmax1)
  have hdensity : ∀ n k, k ∈ states n →
      (k : ℝ) / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) xmax := by
    intro n k hk
    constructor
    · positivity
    · have hkIndex : k ≤ Renewal.StationaryLDP.latticeIndex n xmax := by
        simpa [states] using hk
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      have hfloor : ((Renewal.StationaryLDP.latticeIndex n xmax : ℕ) : ℝ) ≤
          xmax * (n + 1 : ℝ) := Nat.floor_le (mul_nonneg hxmax0 hn)
      have hkReal : (k : ℝ) ≤
          (Renewal.StationaryLDP.latticeIndex n xmax : ℝ) := by
        exact_mod_cast hkIndex
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
        (hkReal.trans hfloor)
  have hresult := restricted_weight_sum_exponent
    weight states witness V minimum error (V xmin)
    (by simpa [error] using tendsto_collectiveApproximationEnvelope a m)
    (by simp [minimum]) hwitnessPotential
    (by
      intro n k hk
      exact collective_weight_pos (n + 1) mu r a m k hmu hr ha.le
        (hvalid n k hk))
    (by
      intro n
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      have hmul : xmin * (n + 1 : ℝ) ≤ xmax * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right hxx hn
      simpa [states, witness] using Nat.floor_mono hmul)
    (by
      intro n k hk
      exact hmin (hdensity n k hk))
    (by
      intro n k hk
      have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
        mu r a m k hmu hr ha.le (hvalid n k hk)
      rw [scaledCollectivePotential_eq_quasipotential
        (n + 1) k (by omega) (hvalid n k hk) r a m] at hb
      simpa [weight, V, error, Nat.cast_add, Nat.cast_one] using hb)
    (by
      intro n
      simp only [states, Finset.card_range]
      exact Nat.add_le_add_right
        (Renewal.StationaryLDP.latticeIndex_le n hxmax0 hxmax1) 1)
  simpa [BirthDeathHitting.prefixWeight, states, weight, V, witness,
    minimum, error] using hresult

/-- The prefix ending one state before the floor barrier has the same
well-dominated exponent as the prefix ending at the barrier. -/
theorem collective_prefix_weight_floorPred_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin) :
    Tendsto (fun n => Real.log (BirthDeathHitting.prefixWeight
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (Renewal.StationaryLDP.latticeIndex n xmax - 1)) / (n + 1 : ℝ))
      atTop (𝓝 (-collectiveQuasipotential r a m xmin)) := by
  let midpoint := (xmin + xmax) / 2
  let midIndex : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n midpoint
  let targetIndex : ℕ → ℕ := fun n =>
    Renewal.StationaryLDP.latticeIndex n xmax - 1
  let upperIndex : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  have hxminMid : xmin ≤ midpoint := by dsimp [midpoint]; linarith
  have hmidMax : midpoint < xmax := by dsimp [midpoint]; linarith
  have hmid0 : 0 ≤ midpoint := hxmin0.trans hxminMid
  have hmax0 : 0 < xmax := lt_of_le_of_lt hxmin0 hxx
  have hminMid : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) midpoint) xmin := by
    intro y hy
    exact hmin ⟨hy.1, hy.2.trans hmidMax.le⟩
  have hlow := collective_prefix_weight_exponent mu r a m xmin midpoint
    hmu hr ha hxmin0 hxminMid (hmidMax.le.trans hxmax1) hminMid
  have hupp := collective_prefix_weight_exponent mu r a m xmin xmax
    hmu hr ha hxmin0 hxx.le hxmax1 hmin
  have horder : ∀ᶠ n in atTop, midIndex n ≤ targetIndex n := by
    have hdensityLt :=
      (Renewal.StationaryLDP.tendsto_latticeDensity midpoint hmid0).eventually_lt
        (tendsto_latticeFloorPredDensity xmax hmax0) hmidMax
    filter_upwards [hdensityLt] with n hn
    have hcast : (midIndex n : ℝ) < (targetIndex n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have htargetUpper : ∀ n, targetIndex n ≤ upperIndex n := fun n => Nat.sub_le _ _
  have hupperValid : ∀ n, upperIndex n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hmax0.le hxmax1
  have hweightPos : ∀ n k, k ≤ upperIndex n → 0 < weight n k := by
    intro n k hk
    exact collective_weight_pos (n + 1) mu r a m k hmu hr ha.le
      (hk.trans (hupperValid n))
  have hbounds : ∀ᶠ n in atTop,
      Real.log (BirthDeathHitting.prefixWeight (weight n) (midIndex n)) /
          (n + 1 : ℝ) ≤
        Real.log (BirthDeathHitting.prefixWeight (weight n) (targetIndex n)) /
          (n + 1 : ℝ) ∧
      Real.log (BirthDeathHitting.prefixWeight (weight n) (targetIndex n)) /
          (n + 1 : ℝ) ≤
        Real.log (BirthDeathHitting.prefixWeight (weight n) (upperIndex n)) /
          (n + 1 : ℝ) := by
    filter_upwards [horder] with n hmidTarget
    have hsumPos (k : ℕ) (hk : k ≤ upperIndex n) :
        0 < BirthDeathHitting.prefixWeight (weight n) k := by
      unfold BirthDeathHitting.prefixWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (hweightPos n l
          ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hk)).le
      · exact ⟨0, by simp, by simp [weight, BirthDeathPotential.weight]⟩
    have hsumMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ upperIndex n) :
        BirthDeathHitting.prefixWeight (weight n) i ≤
          BirthDeathHitting.prefixWeight (weight n) j := by
      unfold BirthDeathHitting.prefixWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hij 1))
      intro k hk _
      exact (hweightPos n k
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj)).le
    constructor
    · apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      exact Real.log_le_log (hsumPos (midIndex n)
        (hmidTarget.trans (htargetUpper n)))
        (hsumMono (midIndex n) (targetIndex n) hmidTarget (htargetUpper n))
    · apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      exact Real.log_le_log (hsumPos (targetIndex n) (htargetUpper n))
        (hsumMono (targetIndex n) (upperIndex n) (htargetUpper n) le_rfl)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [midIndex, weight] using hlow)
    (by simpa [upperIndex, weight] using hupp)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- The exact tail of the collective reversible weights has exponential
scale given by the minimum of the continuum quasipotential on that tail.
Ceiling lattice points keep every discrete state inside the supplied
continuum interval. -/
theorem collective_tail_weight_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin ≤ xmax) (hxmax1 : xmax ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xmin (1 : ℝ)) xmax) :
    Tendsto (fun n => Real.log (BirthDeathHitting.tailWeight
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (latticeCeilIndex n xmin)) / (n + 1 : ℝ))
      atTop (𝓝 (-collectiveQuasipotential r a m xmax)) := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let states : ℕ → Finset ℕ := fun n =>
    Finset.Icc (latticeCeilIndex n xmin) (n + 1)
  let witness : ℕ → ℕ := fun n => latticeCeilIndex n xmax
  let minimum : ℕ → ℝ := fun _ => V xmax
  let error : ℕ → ℝ := fun n => collectiveApproximationEnvelope (n + 1) a m
  have hwitnessPotential : Tendsto (fun n => V
      ((witness n : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (V xmax)) := by
    exact (continuous_collectiveQuasipotential r a m ha.ne').continuousAt.tendsto.comp
      (tendsto_latticeCeilDensity xmax (hxmin0.trans hxx))
  have hceil_le : ∀ n, latticeCeilIndex n xmax ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hmul : xmax * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hxmax1 hn
    calc
      latticeCeilIndex n xmax = ⌈xmax * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  have hvalid : ∀ n k, k ∈ states n → k ≤ n + 1 := by
    intro n k hk
    exact (Finset.mem_Icc.mp hk).2
  have hdensity : ∀ n k, k ∈ states n →
      (k : ℝ) / (n + 1 : ℝ) ∈ Set.Icc xmin (1 : ℝ) := by
    intro n k hk
    have hkBounds := Finset.mem_Icc.mp hk
    constructor
    · have hceil : xmin * (n + 1 : ℝ) ≤
          (latticeCeilIndex n xmin : ℝ) := Nat.le_ceil _
      have hkReal : (latticeCeilIndex n xmin : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hkBounds.1
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
        (hceil.trans hkReal)
    · exact (div_le_one (by positivity : (0 : ℝ) < n + 1)).2
        (by exact_mod_cast hkBounds.2)
  have hresult := restricted_weight_sum_exponent
    weight states witness V minimum error (V xmax)
    (by simpa [error] using tendsto_collectiveApproximationEnvelope a m)
    (by simp [minimum]) hwitnessPotential
    (by
      intro n k hk
      exact collective_weight_pos (n + 1) mu r a m k hmu hr ha.le
        (hvalid n k hk))
    (by
      intro n
      apply Finset.mem_Icc.mpr
      constructor
      · apply Nat.ceil_mono
        exact mul_le_mul_of_nonneg_right hxx (by positivity)
      · exact hceil_le n)
    (by
      intro n k hk
      exact hmin (hdensity n k hk))
    (by
      intro n k hk
      have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
        mu r a m k hmu hr ha.le (hvalid n k hk)
      rw [scaledCollectivePotential_eq_quasipotential
        (n + 1) k (by omega) (hvalid n k hk) r a m] at hb
      simpa [weight, V, error, Nat.cast_add, Nat.cast_one] using hb)
    (by
      intro n
      calc
        (states n).card ≤ (Finset.range (n + 2)).card := by
          apply Finset.card_le_card
          intro k hk
          have hk' := (Finset.mem_Icc.mp hk).2
          simp only [Finset.mem_range]
          omega
        _ = n + 2 := Finset.card_range (n + 2))
  simpa [BirthDeathHitting.tailWeight, states, weight, V, witness,
    minimum, error] using hresult

/-- The tail beginning one state after the floor barrier has the same
upper-well exponent as the canonical ceiling tail. -/
theorem collective_tail_weight_floorSucc_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 ≤ xbarrier) (hxx : xbarrier < xwell) (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell) :
    Tendsto (fun n => Real.log (BirthDeathHitting.tailWeight
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (Renewal.StationaryLDP.latticeIndex n xbarrier + 1)) /
        (n + 1 : ℝ)) atTop
      (𝓝 (-collectiveQuasipotential r a m xwell)) := by
  let midpoint := (xbarrier + xwell) / 2
  let lowerIndex : ℕ → ℕ := fun n => latticeCeilIndex n xbarrier
  let targetIndex : ℕ → ℕ := fun n =>
    Renewal.StationaryLDP.latticeIndex n xbarrier + 1
  let midIndex : ℕ → ℕ := fun n => latticeCeilIndex n midpoint
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  have hbarrierMid : xbarrier ≤ midpoint := by dsimp [midpoint]; linarith
  have hmidWell : midpoint < xwell := by dsimp [midpoint]; linarith
  have hmid0 : 0 ≤ midpoint := hbarrier0.trans hbarrierMid
  have hminMid : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc midpoint (1 : ℝ)) xwell := by
    intro y hy
    exact hmin ⟨hbarrierMid.trans hy.1, hy.2⟩
  have hlow := collective_tail_weight_exponent mu r a m midpoint xwell
    hmu hr ha hmid0 hmidWell.le hwell1 hminMid
  have hupp := collective_tail_weight_exponent mu r a m xbarrier xwell
    hmu hr ha hbarrier0 hxx.le hwell1 hmin
  have hlowerTarget : ∀ n, lowerIndex n ≤ targetIndex n := by
    intro n
    dsimp [lowerIndex, targetIndex, latticeCeilIndex,
      Renewal.StationaryLDP.latticeIndex]
    exact Nat.ceil_le_floor_add_one _
  have htargetMid : ∀ᶠ n in atTop, targetIndex n ≤ midIndex n := by
    have hdensityLt :=
      (tendsto_latticeFloorSuccDensity xbarrier hbarrier0).eventually_lt
        (tendsto_latticeCeilDensity midpoint hmid0) (lt_of_lt_of_le
          (by dsimp [midpoint]; linarith : xbarrier < midpoint) le_rfl)
    filter_upwards [hdensityLt] with n hn
    have hcast : (targetIndex n : ℝ) < (midIndex n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have hmidValid : ∀ n, midIndex n ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hmid1 : midpoint ≤ 1 := hmidWell.le.trans hwell1
    have hmul : midpoint * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hmid1 hn
    calc
      midIndex n = ⌈midpoint * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  have hweightPos : ∀ n k, k ≤ n + 1 → 0 < weight n k := by
    intro n k hk
    exact collective_weight_pos (n + 1) mu r a m k hmu hr ha.le hk
  have hbounds : ∀ᶠ n in atTop,
      Real.log (BirthDeathHitting.tailWeight (weight n) (n + 1) (midIndex n)) /
          (n + 1 : ℝ) ≤
        Real.log (BirthDeathHitting.tailWeight (weight n) (n + 1) (targetIndex n)) /
          (n + 1 : ℝ) ∧
      Real.log (BirthDeathHitting.tailWeight (weight n) (n + 1) (targetIndex n)) /
          (n + 1 : ℝ) ≤
        Real.log (BirthDeathHitting.tailWeight (weight n) (n + 1) (lowerIndex n)) /
          (n + 1 : ℝ) := by
    filter_upwards [htargetMid] with n htargetMidN
    have hsumPos (k : ℕ) (hk : k ≤ n + 1) :
        0 < BirthDeathHitting.tailWeight (weight n) (n + 1) k := by
      unfold BirthDeathHitting.tailWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (hweightPos n l (Finset.mem_Icc.mp hl).2).le
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hweightPos n k hk⟩
    have hsumAnti (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n + 1) :
        BirthDeathHitting.tailWeight (weight n) (n + 1) j ≤
          BirthDeathHitting.tailWeight (weight n) (n + 1) i := by
      unfold BirthDeathHitting.tailWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        have hkb := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨hij.trans hkb.1, hkb.2⟩
      · intro k hk _
        exact (hweightPos n k (Finset.mem_Icc.mp hk).2).le
    constructor
    · apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      exact Real.log_le_log (hsumPos (midIndex n) (hmidValid n))
        (hsumAnti (targetIndex n) (midIndex n) htargetMidN (hmidValid n))
    · apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      exact Real.log_le_log (hsumPos (targetIndex n)
        (htargetMidN.trans (hmidValid n)))
        (hsumAnti (lowerIndex n) (targetIndex n) (hlowerTarget n)
          (htargetMidN.trans (hmidValid n)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [midIndex, weight] using hlow)
    (by simpa [lowerIndex, weight] using hupp)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- On a compact density interval bounded away from the upper endpoint, the
collective birth rate is trapped between positive multiples of the system
size.  Thus this prefactor is subexponential on the switching scale. -/
theorem collectiveBirth_linear_bounds
    (d : ℕ) (hd : 0 < d) (mu r a xmax : ℝ) (m k : ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 ≤ a)
    (hk : k ≤ d)
    (hkx : (k : ℝ) / (d : ℝ) ≤ xmax) (hxmax : xmax < 1) :
    0 < (d : ℝ) * (1 - xmax) * mu * r ∧
      (d : ℝ) * (1 - xmax) * mu * r ≤
        collectiveBirth d mu r a m k ∧
      collectiveBirth d mu r a m k ≤
        (d : ℝ) * mu * r * (1 + a) ^ (m - 1) := by
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hk0 : 0 ≤ (k : ℝ) / (d : ℝ) := by positivity
  have hk1 : (k : ℝ) / (d : ℝ) ≤ 1 :=
    (div_le_one hdReal).2 (by exact_mod_cast hk)
  have honeLower : 1 ≤ 1 + a * ((k : ℝ) / (d : ℝ)) := by
    nlinarith [mul_nonneg ha hk0]
  have honeUpper : 1 + a * ((k : ℝ) / (d : ℝ)) ≤ 1 + a := by
    nlinarith [mul_le_mul_of_nonneg_left hk1 ha]
  have hpowLower : 1 ≤
      (1 + a * ((k : ℝ) / (d : ℝ))) ^ (m - 1) :=
    one_le_pow₀ honeLower
  have hpowUpper :
      (1 + a * ((k : ℝ) / (d : ℝ))) ^ (m - 1) ≤
        (1 + a) ^ (m - 1) :=
    pow_le_pow_left₀ (by linarith : 0 ≤ 1 + a * ((k : ℝ) / (d : ℝ)))
      honeUpper _
  have hbase : 1 + a * (k : ℝ) / (d : ℝ) =
      1 + a * ((k : ℝ) / (d : ℝ)) := by ring
  rw [collectiveBirth_eq_manuscript d hd mu r a m k hk, hbase]
  refine ⟨mul_pos (mul_pos (mul_pos hdReal (sub_pos.mpr hxmax)) hmu) hr, ?_, ?_⟩
  · have hgap : 1 - xmax ≤ 1 - (k : ℝ) / (d : ℝ) := by linarith
    calc
      (d : ℝ) * (1 - xmax) * mu * r =
          (d : ℝ) * (1 - xmax) * mu * r * 1 := by ring
      _ ≤ (d : ℝ) * (1 - (k : ℝ) / (d : ℝ)) * mu * r *
          (1 + a * ((k : ℝ) / (d : ℝ))) ^ (m - 1) := by
        gcongr
  · have hgap : 1 - (k : ℝ) / (d : ℝ) ≤ 1 := by linarith
    calc
      (d : ℝ) * (1 - (k : ℝ) / (d : ℝ)) * mu * r *
          (1 + a * ((k : ℝ) / (d : ℝ))) ^ (m - 1) ≤
          (d : ℝ) * 1 * mu * r * (1 + a) ^ (m - 1) := by
        gcongr
      _ = (d : ℝ) * mu * r * (1 + a) ^ (m - 1) := by ring

/-- On a compact density interval bounded away from zero, the collective
death rate is likewise trapped between positive multiples of system size. -/
theorem collectiveDeath_linear_bounds
    (d : ℕ) (hd : 0 < d) (mu xmin : ℝ) (k : ℕ)
    (hmu : 0 < mu) (hxmin : 0 < xmin)
    (hkx : xmin ≤ (k : ℝ) / (d : ℝ)) (hk : k ≤ d) :
    0 < mu * (d : ℝ) * xmin ∧
      mu * (d : ℝ) * xmin ≤ collectiveDeath mu k ∧
      collectiveDeath mu k ≤ mu * (d : ℝ) := by
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hkLower : xmin * (d : ℝ) ≤ (k : ℝ) :=
    (le_div_iff₀ hdReal).mp hkx
  have hkUpper : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
  unfold collectiveDeath
  refine ⟨mul_pos (mul_pos hmu hdReal) hxmin, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hkLower hmu.le]
  · exact mul_le_mul_of_nonneg_left hkUpper hmu.le

/-- The logarithm of a positive linear prefactor is negligible after
division by the system size. -/
theorem tendsto_log_linear_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (c * (n + 1 : ℝ)) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hconst : Tendsto (fun n : ℕ => Real.log c / (n + 1 : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcast
  have hlog : Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_apply, id_eq] using
      (Real.isLittleO_log_id_atTop.comp_tendsto hcast).tendsto_div_nhds_zero
  convert hconst.add hlog using 1
  · funext n
    rw [Real.log_mul hc.ne' (by positivity : (0 : ℝ) < n + 1).ne', add_div]
  · ring

/-- Along any sequence of lattice states staying below a fixed density
strictly less than one, the normalized logarithm of the collective birth
rate tends to zero. -/
theorem collectiveBirth_log_subexponential
    (mu r a xmax : ℝ) (m : ℕ) (k : ℕ → ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 ≤ a) (hxmax : xmax < 1)
    (hk : ∀ n, k n ≤ n + 1)
    (hkx : ∀ n, (k n : ℝ) / (n + 1 : ℝ) ≤ xmax) :
    Tendsto (fun n => Real.log
      (collectiveBirth (n + 1) mu r a m (k n)) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  let lower : ℝ := (1 - xmax) * mu * r
  let upper : ℝ := mu * r * (1 + a) ^ (m - 1)
  have hlowerPos : 0 < lower := by
    dsimp [lower]
    positivity
  have hupperPos : 0 < upper := by
    dsimp [upper]
    positivity
  have hlower := tendsto_log_linear_div lower hlowerPos
  have hupper := tendsto_log_linear_div upper hupperPos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hb := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m (k n) hmu hr ha (hk n)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkx n) hxmax
    have hlog := Real.log_le_log hb.1 hb.2.1
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    simpa [lower, mul_assoc, mul_left_comm, mul_comm] using hlog
  · intro n
    have hb := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m (k n) hmu hr ha (hk n)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkx n) hxmax
    have hbirthPos : 0 < collectiveBirth (n + 1) mu r a m (k n) :=
      hb.1.trans_le hb.2.1
    have hlog := Real.log_le_log hbirthPos hb.2.2
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    simpa [upper, mul_assoc, mul_left_comm, mul_comm] using hlog

/-- Along any sequence of lattice states staying above a fixed positive
density, the normalized logarithm of the collective death rate tends to
zero. -/
theorem collectiveDeath_log_subexponential
    (mu xmin : ℝ) (k : ℕ → ℕ)
    (hmu : 0 < mu) (hxmin : 0 < xmin)
    (hk : ∀ n, k n ≤ n + 1)
    (hkx : ∀ n, xmin ≤ (k n : ℝ) / (n + 1 : ℝ)) :
    Tendsto (fun n => Real.log (collectiveDeath mu (k n)) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  let lower : ℝ := mu * xmin
  let upper : ℝ := mu
  have hlowerPos : 0 < lower := mul_pos hmu hxmin
  have hlower := tendsto_log_linear_div lower hlowerPos
  have hupper := tendsto_log_linear_div upper hmu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hb := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xmin (k n) hmu hxmin
        (by simpa [Nat.cast_add, Nat.cast_one] using hkx n) (hk n)
    have hlog := Real.log_le_log hb.1 hb.2.1
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    simpa [lower, mul_assoc, mul_left_comm, mul_comm] using hlog
  · intro n
    have hb := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xmin (k n) hmu hxmin
        (by simpa [Nat.cast_add, Nat.cast_one] using hkx n) (hk n)
    have hdeathPos : 0 < collectiveDeath mu (k n) := hb.1.trans_le hb.2.1
    have hlog := Real.log_le_log hdeathPos hb.2.2
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    simpa [upper, mul_assoc, mul_left_comm, mul_comm] using hlog

/-- The concrete reversible weight at a canonical lattice approximation has
the pointwise quasipotential exponent. -/
theorem collective_lattice_weight_exponent
    (mu r a : ℝ) (m : ℕ) (x : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n => Real.log (BirthDeathPotential.weight
      (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)
      (Renewal.StationaryLDP.latticeIndex n x)) / (n + 1 : ℝ))
      atTop (𝓝 (-collectiveQuasipotential r a m x)) := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let density : ℕ → ℝ := fun n =>
    (Renewal.StationaryLDP.latticeIndex n x : ℝ) / (n + 1 : ℝ)
  let value : ℕ → ℝ := fun n => Real.log (BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)
    (Renewal.StationaryLDP.latticeIndex n x)) / (n + 1 : ℝ)
  let error : ℕ → ℝ := fun n => collectiveApproximationEnvelope (n + 1) a m
  have hV : Tendsto (fun n => V (density n)) atTop (𝓝 (V x)) := by
    exact (continuous_collectiveQuasipotential r a m ha.ne').continuousAt.tendsto.comp
      (Renewal.StationaryLDP.tendsto_latticeDensity x hx0)
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa [error] using tendsto_collectiveApproximationEnvelope a m
  have hlower : Tendsto (fun n => -V (density n) - error n)
      atTop (𝓝 (-V x)) := by
    simpa using hV.neg.sub herr
  have hupper : Tendsto (fun n => -V (density n) + error n)
      atTop (𝓝 (-V x)) := by
    simpa using hV.neg.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hk := Renewal.StationaryLDP.latticeIndex_le n hx0 hx1
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (Renewal.StationaryLDP.latticeIndex n x)
      hmu hr ha.le hk
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (Renewal.StationaryLDP.latticeIndex n x)
      (by omega) hk r a m] at hb
    have := (abs_le.mp hb).1
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at this ⊢
    linarith
  · intro n
    have hk := Renewal.StationaryLDP.latticeIndex_le n hx0 hx1
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (Renewal.StationaryLDP.latticeIndex n x)
      hmu hr ha.le hk
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (Renewal.StationaryLDP.latticeIndex n x)
      (by omega) hk r a m] at hb
    have := (abs_le.mp hb).2
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at this ⊢
    linarith

/-- The reversible-weight exponent is stable under any valid lattice indices
whose densities converge to the same continuum point. -/
theorem collective_weight_exponent_of_density
    (mu r a : ℝ) (m : ℕ) (x : ℝ) (index : ℕ → ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hindex : ∀ n, index n ≤ n + 1)
    (hdensity : Tendsto (fun n => (index n : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x)) :
    Tendsto (fun n => Real.log (BirthDeathPotential.weight
      (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) (index n)) /
        (n + 1 : ℝ)) atTop (𝓝 (-collectiveQuasipotential r a m x)) := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let density : ℕ → ℝ := fun n => (index n : ℝ) / (n + 1 : ℝ)
  let value : ℕ → ℝ := fun n => Real.log (BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) (index n)) /
      (n + 1 : ℝ)
  let error : ℕ → ℝ := fun n => collectiveApproximationEnvelope (n + 1) a m
  have hV : Tendsto (fun n => V (density n)) atTop (𝓝 (V x)) :=
    (continuous_collectiveQuasipotential r a m ha.ne').continuousAt.tendsto.comp
      (by simpa [density] using hdensity)
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa [error] using tendsto_collectiveApproximationEnvelope a m
  have hlower : Tendsto (fun n => -V (density n) - error n)
      atTop (𝓝 (-V x)) := by simpa using hV.neg.sub herr
  have hupper : Tendsto (fun n => -V (density n) + error n)
      atTop (𝓝 (-V x)) := by simpa using hV.neg.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (index n) hmu hr ha.le (hindex n)
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (index n) (by omega) (hindex n) r a m] at hb
    have hbound := (abs_le.mp hb).1
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at hbound ⊢
    linarith
  · intro n
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (index n) hmu hr ha.le (hindex n)
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (index n) (by omega) (hindex n) r a m] at hb
    have hbound := (abs_le.mp hb).2
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at hbound ⊢
    linarith
/-- The last upward summand at a continuum barrier has exponent equal to the
quasipotential rise from the minimizing well to that barrier. -/
theorem collective_upwardTerm_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin ≤ xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin) :
    Tendsto (fun n => Real.log (BirthDeathHitting.upwardTerm
      (collectiveBirth (n + 1) mu r a m)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (Renewal.StationaryLDP.latticeIndex n xmax)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let index : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let prefixSum : ℕ → ℝ := fun n => BirthDeathHitting.prefixWeight
    (weight n) (index n)
  have hxmax0 : 0 ≤ xmax := hxmin0.trans hxx
  have hindex : ∀ n, index n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hxmax0 hxmax1.le
  have hdensity : ∀ n, (index n : ℝ) / (n + 1 : ℝ) ≤ xmax := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hfloor : ((index n : ℕ) : ℝ) ≤ xmax * (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg hxmax0 hn)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hfloor
  have hprefix := collective_prefix_weight_exponent mu r a m xmin xmax
    hmu.ne' hr ha hxmin0 hxx hxmax1.le hmin
  have hbirth := collectiveBirth_log_subexponential mu r a xmax m index
    hmu hr ha.le hxmax1 hindex hdensity
  have hweight := collective_lattice_weight_exponent mu r a m xmax
    hmu.ne' hr ha hxmax0 hxmax1.le
  have hprefixPos : ∀ n, 0 < prefixSum n := by
    intro n
    unfold prefixSum BirthDeathHitting.prefixWeight
    apply Finset.sum_pos'
    · intro k hk
      exact (collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (hindex n))).le
    · refine ⟨0, by simp, ?_⟩
      simp [weight, BirthDeathPotential.weight]
  have hbirthPos : ∀ n, 0 < collectiveBirth (n + 1) mu r a m (index n) := by
    intro n
    have hb := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m (index n) hmu hr ha.le (hindex n)
      (by simpa [Nat.cast_add, Nat.cast_one] using hdensity n) hxmax1
    exact hb.1.trans_le hb.2.1
  have hweightPos : ∀ n, 0 < weight n (index n) := by
    intro n
    exact collective_weight_pos (n + 1) mu r a m (index n)
      hmu.ne' hr ha.le (hindex n)
  have heq : (fun n => Real.log (BirthDeathHitting.upwardTerm
      (collectiveBirth (n + 1) mu r a m) (weight n) (index n)) /
        (n + 1 : ℝ)) =
      fun n => Real.log (prefixSum n) / (n + 1 : ℝ) -
        Real.log (collectiveBirth (n + 1) mu r a m (index n)) / (n + 1 : ℝ) -
        Real.log (weight n (index n)) / (n + 1 : ℝ) := by
    funext n
    rw [BirthDeathHitting.upwardTerm,
      Real.log_div (hprefixPos n).ne'
        (mul_ne_zero (hbirthPos n).ne' (hweightPos n).ne'),
      Real.log_mul (hbirthPos n).ne' (hweightPos n).ne']
    ring
  rw [heq]
  convert hprefix.sub hbirth |>.sub hweight using 1
  all_goals ring

/-- The last summand in the manuscript's floor-to-floor upward hitting sum
has the full quasipotential barrier exponent. -/
theorem collective_upwardFloorPredTerm_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin) :
    Tendsto (fun n => Real.log (BirthDeathHitting.upwardTerm
      (collectiveBirth (n + 1) mu r a m)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (Renewal.StationaryLDP.latticeIndex n xmax - 1)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let index : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax - 1
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let prefixSum : ℕ → ℝ := fun n => BirthDeathHitting.prefixWeight
    (weight n) (index n)
  have hxmax0 : 0 < xmax := lt_of_le_of_lt hxmin0 hxx
  have hindex : ∀ n, index n ≤ n + 1 := fun n =>
    (Nat.sub_le _ _).trans
      (Renewal.StationaryLDP.latticeIndex_le n hxmax0.le hxmax1.le)
  have hdensityUpper : ∀ n, (index n : ℝ) / (n + 1 : ℝ) ≤ xmax := by
    intro n
    have hle : index n ≤ Renewal.StationaryLDP.latticeIndex n xmax := Nat.sub_le _ _
    have hfloor : ((Renewal.StationaryLDP.latticeIndex n xmax : ℕ) : ℝ) ≤
        xmax * (n + 1 : ℝ) := Nat.floor_le (mul_nonneg hxmax0.le (by positivity))
    have hcast : (index n : ℝ) ≤
        (Renewal.StationaryLDP.latticeIndex n xmax : ℝ) := by exact_mod_cast hle
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (hcast.trans hfloor)
  have hdensity := tendsto_latticeFloorPredDensity xmax hxmax0
  have hprefix := collective_prefix_weight_floorPred_exponent
    mu r a m xmin xmax hmu.ne' hr ha hxmin0 hxx hxmax1.le hmin
  have hbirth := collectiveBirth_log_subexponential mu r a xmax m index
    hmu hr ha.le hxmax1 hindex hdensityUpper
  have hweight := collective_weight_exponent_of_density mu r a m xmax index
    hmu.ne' hr ha hindex hdensity
  have hprefixPos : ∀ n, 0 < prefixSum n := by
    intro n
    unfold prefixSum BirthDeathHitting.prefixWeight
    apply Finset.sum_pos'
    · intro k hk
      exact (collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (hindex n))).le
    · exact ⟨0, by simp, by simp [weight, BirthDeathPotential.weight]⟩
  have hbirthPos : ∀ n, 0 < collectiveBirth (n + 1) mu r a m (index n) := by
    intro n
    have hb := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m (index n) hmu hr ha.le (hindex n)
      (by simpa [Nat.cast_add, Nat.cast_one] using hdensityUpper n) hxmax1
    exact hb.1.trans_le hb.2.1
  have hweightPos : ∀ n, 0 < weight n (index n) := by
    intro n
    exact collective_weight_pos (n + 1) mu r a m (index n)
      hmu.ne' hr ha.le (hindex n)
  have heq : (fun n => Real.log (BirthDeathHitting.upwardTerm
      (collectiveBirth (n + 1) mu r a m) (weight n) (index n)) /
        (n + 1 : ℝ)) =
      fun n => Real.log (prefixSum n) / (n + 1 : ℝ) -
        Real.log (collectiveBirth (n + 1) mu r a m (index n)) / (n + 1 : ℝ) -
        Real.log (weight n (index n)) / (n + 1 : ℝ) := by
    funext n
    rw [BirthDeathHitting.upwardTerm,
      Real.log_div (hprefixPos n).ne'
        (mul_ne_zero (hbirthPos n).ne' (hweightPos n).ne'),
      Real.log_mul (hbirthPos n).ne' (hweightPos n).ne']
    ring
  rw [heq]
  convert hprefix.sub hbirth |>.sub hweight using 1
  all_goals ring

/-- The same pointwise reversible-weight exponent holds for canonical upper
(ceiling) lattice approximations. -/
theorem collective_ceil_lattice_weight_exponent
    (mu r a : ℝ) (m : ℕ) (x : ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n => Real.log (BirthDeathPotential.weight
      (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)
      (latticeCeilIndex n x)) / (n + 1 : ℝ))
      atTop (𝓝 (-collectiveQuasipotential r a m x)) := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let density : ℕ → ℝ := fun n => (latticeCeilIndex n x : ℝ) / (n + 1 : ℝ)
  let value : ℕ → ℝ := fun n => Real.log (BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)
    (latticeCeilIndex n x)) / (n + 1 : ℝ)
  let error : ℕ → ℝ := fun n => collectiveApproximationEnvelope (n + 1) a m
  have hV : Tendsto (fun n => V (density n)) atTop (𝓝 (V x)) := by
    exact (continuous_collectiveQuasipotential r a m ha.ne').continuousAt.tendsto.comp
      (tendsto_latticeCeilDensity x hx0)
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa [error] using tendsto_collectiveApproximationEnvelope a m
  have hlower : Tendsto (fun n => -V (density n) - error n)
      atTop (𝓝 (-V x)) := by simpa using hV.neg.sub herr
  have hupper : Tendsto (fun n => -V (density n) + error n)
      atTop (𝓝 (-V x)) := by simpa using hV.neg.add herr
  have hindex : ∀ n, latticeCeilIndex n x ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hmul : x * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hx1 hn
    calc
      latticeCeilIndex n x = ⌈x * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hk := hindex n
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (latticeCeilIndex n x) hmu hr ha.le hk
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (latticeCeilIndex n x) (by omega) hk r a m] at hb
    have h := (abs_le.mp hb).1
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at h ⊢
    linarith
  · intro n
    have hk := hindex n
    have hb := normalized_log_weight_uniform_bound (n + 1) (by omega)
      mu r a m (latticeCeilIndex n x) hmu hr ha.le hk
    rw [scaledCollectivePotential_eq_quasipotential
      (n + 1) (latticeCeilIndex n x) (by omega) hk r a m] at hb
    have h := (abs_le.mp hb).2
    dsimp [value, V, density, error]
    norm_num [Nat.cast_add, Nat.cast_one] at h ⊢
    linarith

/-- The first downward summand at a continuum barrier has exponent equal to
the quasipotential rise from the upper minimizing well to that barrier. -/
theorem collective_downwardTerm_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier ≤ xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell) :
    Tendsto (fun n => Real.log (BirthDeathHitting.downwardTerm
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (latticeCeilIndex n xbarrier)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let index : ℕ → ℕ := fun n => latticeCeilIndex n xbarrier
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let tailSum : ℕ → ℝ := fun n => BirthDeathHitting.tailWeight
    (weight n) (n + 1) (index n)
  have hbarrier1 : xbarrier ≤ 1 := hxx.trans hwell1
  have hindex : ∀ n, index n ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hmul : xbarrier * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hbarrier1 hn
    calc
      index n = ⌈xbarrier * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  have hdensity : ∀ n, xbarrier ≤ (index n : ℝ) / (n + 1 : ℝ) := by
    intro n
    have hceil : xbarrier * (n + 1 : ℝ) ≤ (index n : ℝ) := Nat.le_ceil _
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hceil
  have htail := collective_tail_weight_exponent mu r a m xbarrier xwell
    hmu.ne' hr ha hbarrier0.le hxx hwell1 hmin
  have hdeath := collectiveDeath_log_subexponential mu xbarrier index
    hmu hbarrier0 hindex hdensity
  have hweight := collective_ceil_lattice_weight_exponent mu r a m xbarrier
    hmu.ne' hr ha hbarrier0.le hbarrier1
  have htailPos : ∀ n, 0 < tailSum n := by
    intro n
    unfold tailSum BirthDeathHitting.tailWeight
    apply Finset.sum_pos'
    · intro k hk
      exact (collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le
        (Finset.mem_Icc.mp hk).2).le
    · refine ⟨index n, Finset.mem_Icc.mpr ⟨le_rfl, hindex n⟩, ?_⟩
      exact collective_weight_pos (n + 1) mu r a m (index n)
        hmu.ne' hr ha.le (hindex n)
  have hdeathPos : ∀ n, 0 < collectiveDeath mu (index n) := by
    intro n
    have hb := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xbarrier (index n) hmu hbarrier0
      (by simpa [Nat.cast_add, Nat.cast_one] using hdensity n) (hindex n)
    exact hb.1.trans_le hb.2.1
  have hweightPos : ∀ n, 0 < weight n (index n) := by
    intro n
    exact collective_weight_pos (n + 1) mu r a m (index n)
      hmu.ne' hr ha.le (hindex n)
  have heq : (fun n => Real.log (BirthDeathHitting.downwardTerm
      (collectiveDeath mu) (weight n) (n + 1) (index n)) / (n + 1 : ℝ)) =
      fun n => Real.log (tailSum n) / (n + 1 : ℝ) -
        Real.log (collectiveDeath mu (index n)) / (n + 1 : ℝ) -
        Real.log (weight n (index n)) / (n + 1 : ℝ) := by
    funext n
    rw [BirthDeathHitting.downwardTerm,
      Real.log_div (htailPos n).ne'
        (mul_ne_zero (hdeathPos n).ne' (hweightPos n).ne'),
      Real.log_mul (hdeathPos n).ne' (hweightPos n).ne']
    ring
  rw [heq]
  convert htail.sub hdeath |>.sub hweight using 1
  all_goals ring

/-- The first summand in the manuscript's floor-to-floor downward hitting sum
has the full upper-well quasipotential barrier exponent. -/
theorem collective_downwardFloorSuccTerm_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier < xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell) :
    Tendsto (fun n => Real.log (BirthDeathHitting.downwardTerm
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (Renewal.StationaryLDP.latticeIndex n xbarrier + 1)) /
        (n + 1 : ℝ)) atTop
      (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let index : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xbarrier + 1
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let tailSum : ℕ → ℝ := fun n => BirthDeathHitting.tailWeight
    (weight n) (n + 1) (index n)
  have hbarrier1 : xbarrier < 1 := hxx.trans_le hwell1
  have hindex : ∀ n, index n ≤ n + 1 := by
    intro n
    have hmulNonneg : 0 ≤ xbarrier * (n + 1 : ℝ) := by positivity
    have hmulLt : xbarrier * (n + 1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      simpa only [Nat.cast_add, Nat.cast_one, one_mul] using
        mul_lt_mul_of_pos_right hbarrier1 hn
    have hfloorLt : Renewal.StationaryLDP.latticeIndex n xbarrier < n + 1 := by
      unfold Renewal.StationaryLDP.latticeIndex
      exact (Nat.floor_lt hmulNonneg).mpr hmulLt
    dsimp [index]
    omega
  have hdensityLower : ∀ n, xbarrier ≤ (index n : ℝ) / (n + 1 : ℝ) := by
    intro n
    have hfloorSucc : xbarrier * (n + 1 : ℝ) < (index n : ℝ) := by
      simpa [index] using Nat.lt_floor_add_one (xbarrier * (n + 1 : ℝ))
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hfloorSucc.le
  have hdensity := tendsto_latticeFloorSuccDensity xbarrier hbarrier0.le
  have htail := collective_tail_weight_floorSucc_exponent
    mu r a m xbarrier xwell hmu.ne' hr ha hbarrier0.le hxx hwell1 hmin
  have hdeath := collectiveDeath_log_subexponential mu xbarrier index
    hmu hbarrier0 hindex hdensityLower
  have hweight := collective_weight_exponent_of_density mu r a m xbarrier index
    hmu.ne' hr ha hindex hdensity
  have htailPos : ∀ n, 0 < tailSum n := by
    intro n
    unfold tailSum BirthDeathHitting.tailWeight
    apply Finset.sum_pos'
    · intro k hk
      exact (collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le
        (Finset.mem_Icc.mp hk).2).le
    · exact ⟨index n, Finset.mem_Icc.mpr ⟨le_rfl, hindex n⟩,
        collective_weight_pos (n + 1) mu r a m (index n)
          hmu.ne' hr ha.le (hindex n)⟩
  have hdeathPos : ∀ n, 0 < collectiveDeath mu (index n) := by
    intro n
    have hb := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xbarrier (index n) hmu hbarrier0
      (by simpa [Nat.cast_add, Nat.cast_one] using hdensityLower n) (hindex n)
    exact hb.1.trans_le hb.2.1
  have hweightPos : ∀ n, 0 < weight n (index n) := by
    intro n
    exact collective_weight_pos (n + 1) mu r a m (index n)
      hmu.ne' hr ha.le (hindex n)
  have heq : (fun n => Real.log (BirthDeathHitting.downwardTerm
      (collectiveDeath mu) (weight n) (n + 1) (index n)) / (n + 1 : ℝ)) =
      fun n => Real.log (tailSum n) / (n + 1 : ℝ) -
        Real.log (collectiveDeath mu (index n)) / (n + 1 : ℝ) -
        Real.log (weight n (index n)) / (n + 1 : ℝ) := by
    funext n
    rw [BirthDeathHitting.downwardTerm,
      Real.log_div (htailPos n).ne'
        (mul_ne_zero (hdeathPos n).ne' (hweightPos n).ne'),
      Real.log_mul (hdeathPos n).ne' (hweightPos n).ne']
    ring
  rw [heq]
  convert htail.sub hdeath |>.sub hweight using 1
  all_goals ring

/-- A finite sum inherits an exponential limit from one matching witness and
a uniform exponential upper bound on every summand. -/
theorem finite_sum_exponent_of_witness_and_uniform_upper
    (states : ℕ → Finset ℕ) (term : ℕ → ℕ → ℝ) (witness : ℕ → ℕ)
    (barrier : ℝ) (error : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hpos : ∀ n k, k ∈ states n → 0 < term n k)
    (hwitnessMem : ∀ n, witness n ∈ states n)
    (hwitness : Tendsto (fun n => Real.log (term n (witness n)) /
      (n + 1 : ℝ)) atTop (𝓝 barrier))
    (hupper : ∀ n k, k ∈ states n →
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n)
    (hcard : ∀ n, (states n).card ≤ n + 2) :
    Tendsto (fun n => Real.log (∑ k ∈ states n, term n k) /
      (n + 1 : ℝ)) atTop (𝓝 barrier) := by
  let correction : ℕ → ℝ := fun n =>
    Real.log ((states n).card : ℝ) / (n + 1 : ℝ)
  have hcardPos : ∀ n, 0 < ((states n).card : ℝ) := by
    intro n
    exact_mod_cast Finset.card_pos.mpr ⟨witness n, hwitnessMem n⟩
  have hcorrection : Tendsto correction atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      Renewal.StationaryLDP.tendsto_log_lattice_card_div
    · intro n
      exact div_nonneg (Real.log_nonneg (by
        exact_mod_cast Finset.one_le_card.mpr ⟨witness n, hwitnessMem n⟩))
        (by positivity)
    · intro n
      apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      apply Real.log_le_log (hcardPos n)
      exact_mod_cast hcard n
  have hbounds : ∀ n,
      Real.log (term n (witness n)) / (n + 1 : ℝ) ≤
          Real.log (∑ k ∈ states n, term n k) / (n + 1 : ℝ) ∧
        Real.log (∑ k ∈ states n, term n k) / (n + 1 : ℝ) ≤
          barrier + error n + correction n := by
    intro n
    have hfinite := Renewal.StationaryLDP.finite_log_sum_bounds
      (states n) (term n) (n + 1 : ℝ)
      (Real.log (term n (witness n)) / (n + 1 : ℝ))
      (barrier + error n) (by positivity)
      (fun k hk => hpos n k hk) (fun k hk => hupper n k hk)
      ⟨witness n, hwitnessMem n, le_rfl⟩
    simpa [correction] using hfinite
  have hupperLimit : Tendsto (fun n => barrier + error n + correction n)
      atTop (𝓝 barrier) := by
    simpa using (tendsto_const_nhds.add herror).add hcorrection
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hwitness hupperLimit
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

/-- Eventual variant of the finite-sum exponent transfer.  It permits the
canonical floor/ceiling interval to be empty at finitely many small system
sizes, while retaining the full asymptotic conclusion. -/
theorem finite_sum_exponent_of_eventual_witness_and_upper
    (states : ℕ → Finset ℕ) (term : ℕ → ℕ → ℝ) (witness : ℕ → ℕ)
    (barrier : ℝ) (error : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hpos : ∀ n k, k ∈ states n → 0 < term n k)
    (hwitnessMem : ∀ᶠ n in atTop, witness n ∈ states n)
    (hwitness : Tendsto (fun n => Real.log (term n (witness n)) /
      (n + 1 : ℝ)) atTop (𝓝 barrier))
    (hupper : ∀ᶠ n in atTop, ∀ k ∈ states n,
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n)
    (hcard : ∀ n, (states n).card ≤ n + 2) :
    Tendsto (fun n => Real.log (∑ k ∈ states n, term n k) /
      (n + 1 : ℝ)) atTop (𝓝 barrier) := by
  let correction : ℕ → ℝ := fun n =>
    Real.log ((states n).card : ℝ) / (n + 1 : ℝ)
  have hcorrection : Tendsto correction atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      Renewal.StationaryLDP.tendsto_log_lattice_card_div
    · filter_upwards [hwitnessMem] with n hn
      exact div_nonneg (Real.log_nonneg (by
        exact_mod_cast Finset.one_le_card.mpr ⟨witness n, hn⟩)) (by positivity)
    · filter_upwards [hwitnessMem] with n hn
      apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
      apply Real.log_le_log (by
        exact_mod_cast Finset.card_pos.mpr ⟨witness n, hn⟩)
      exact_mod_cast hcard n
  have hbounds : ∀ᶠ n in atTop,
      Real.log (term n (witness n)) / (n + 1 : ℝ) ≤
          Real.log (∑ k ∈ states n, term n k) / (n + 1 : ℝ) ∧
        Real.log (∑ k ∈ states n, term n k) / (n + 1 : ℝ) ≤
          barrier + error n + correction n := by
    filter_upwards [hwitnessMem, hupper] with n hn huppern
    have hfinite := Renewal.StationaryLDP.finite_log_sum_bounds
      (states n) (term n) (n + 1 : ℝ)
      (Real.log (term n (witness n)) / (n + 1 : ℝ))
      (barrier + error n) (by positivity)
      (fun k hk => hpos n k hk) (fun k hk => huppern k hk)
      ⟨witness n, hn, le_rfl⟩
    simpa [correction] using hfinite
  have hupperLimit : Tendsto (fun n => barrier + error n + correction n)
      atTop (𝓝 barrier) := by
    simpa using (tendsto_const_nhds.add herror).add hcorrection
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hwitness hupperLimit
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- Explicit finite-size error in the upper bound for collective upward
hitting-time summands. -/
noncomputable def collectiveUpwardTermError
    (d : ℕ) (mu r a xmax : ℝ) (m : ℕ) : ℝ :=
  2 * collectiveApproximationEnvelope d a m +
    Real.log (d + 1 : ℝ) / (d : ℝ) -
    Real.log ((1 - xmax) * mu * r * (d : ℝ)) / (d : ℝ)

/-- The explicit upward-term error vanishes with system size. -/
theorem tendsto_collectiveUpwardTermError
    (mu r a xmax : ℝ) (m : ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (hxmax : xmax < 1) :
    Tendsto (fun n => collectiveUpwardTermError (n + 1) mu r a xmax m)
      atTop (𝓝 0) := by
  have henvelope := (tendsto_collectiveApproximationEnvelope a m).const_mul 2
  have hcard := Renewal.StationaryLDP.tendsto_log_lattice_card_div
  have hlinear := tendsto_log_linear_div ((1 - xmax) * mu * r) (by positivity)
  convert (henvelope.add hcard).sub hlinear using 1
  · funext n
    unfold collectiveUpwardTermError
    norm_num [Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  · norm_num

/-- Every upward hitting-time summand between a well minimizer and a barrier
is bounded by the barrier exponent plus an explicit vanishing finite-size
error. -/
theorem collective_upwardTerm_log_upper
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m k : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmax : xmax < 1) (hk : k ≤ d)
    (hkmin : xmin ≤ (k : ℝ) / (d : ℝ))
    (hkmax : (k : ℝ) / (d : ℝ) ≤ xmax)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xmin xmax) xmax) :
    Real.log (BirthDeathHitting.upwardTerm
      (collectiveBirth d mu r a m)
      (BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu)) k) / (d : ℝ) ≤
      collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin +
        collectiveUpwardTermError d mu r a xmax m := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let weight : ℕ → ℝ := BirthDeathPotential.weight
    (collectiveBirth d mu r a m) (collectiveDeath mu)
  let envelope : ℝ := collectiveApproximationEnvelope d a m
  let prefixSum : ℝ := BirthDeathHitting.prefixWeight weight k
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hweightPos : ∀ l, l ≤ d → 0 < weight l := by
    intro l hl
    exact collective_weight_pos d mu r a m l hmu.ne' hr ha.le hl
  have hprefixPos : 0 < prefixSum := by
    unfold prefixSum BirthDeathHitting.prefixWeight
    apply Finset.sum_pos'
    · intro l hl
      exact (hweightPos l ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hk)).le
    · exact ⟨0, by simp, by simp [weight]⟩
  have hprefixUpper : Real.log prefixSum / (d : ℝ) ≤
      -V xmin + envelope + Real.log (d + 1 : ℝ) / (d : ℝ) := by
    have hfinite := Renewal.StationaryLDP.finite_log_sum_bounds
      (Finset.range (k + 1)) weight (d : ℝ)
      (Real.log (weight 0) / (d : ℝ)) (-V xmin + envelope) hdReal
      (by
        intro l hl
        exact hweightPos l
          ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hk))
      (by
        intro l hl
        have hlk : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        have hld : l ≤ d := hlk.trans hk
        have hb := normalized_log_weight_uniform_bound d hd mu r a m l
          hmu.ne' hr ha.le hld
        rw [scaledCollectivePotential_eq_quasipotential d l hd hld r a m] at hb
        have habs := (abs_le.mp hb).2
        have hldensity : (l : ℝ) / (d : ℝ) ≤ xmax := by
          have hlkReal : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
          exact ((div_le_div_iff_of_pos_right hdReal).2 hlkReal).trans hkmax
        have hVmin : V xmin ≤ V ((l : ℝ) / (d : ℝ)) :=
          hmin ⟨by positivity, hldensity⟩
        dsimp [weight, V, envelope]
        linarith)
      ⟨0, by simp, le_rfl⟩
    have hcard : k + 1 ≤ d + 1 := Nat.add_le_add_right hk 1
    have hlogCard : Real.log ((Finset.range (k + 1)).card : ℝ) / (d : ℝ) ≤
        Real.log (d + 1 : ℝ) / (d : ℝ) := by
      apply (div_le_div_iff_of_pos_right hdReal).2
      apply Real.log_le_log (by positivity)
      simpa using hcard
    change Real.log (∑ l ∈ Finset.range (k + 1), weight l) / (d : ℝ) ≤
      -V xmin + envelope + Real.log (d + 1 : ℝ) / (d : ℝ)
    linarith [hfinite.2, hlogCard]
  have hrate := collectiveBirth_linear_bounds d hd mu r a xmax m k
    hmu hr ha.le hk hkmax hxmax
  have hbirthPos : 0 < collectiveBirth d mu r a m k :=
    hrate.1.trans_le hrate.2.1
  have hrateLog := Real.log_le_log hrate.1 hrate.2.1
  have hrateLower :
      Real.log ((1 - xmax) * mu * r * (d : ℝ)) / (d : ℝ) ≤
        Real.log (collectiveBirth d mu r a m k) / (d : ℝ) := by
    apply (div_le_div_iff_of_pos_right hdReal).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hrateLog
  have hb := normalized_log_weight_uniform_bound d hd mu r a m k
    hmu.ne' hr ha.le hk
  rw [scaledCollectivePotential_eq_quasipotential d k hd hk r a m] at hb
  have hweightLower := (abs_le.mp hb).1
  have hkVmax : V ((k : ℝ) / (d : ℝ)) ≤ V xmax :=
    hmax ⟨hkmin, hkmax⟩
  have hweightNeg :
      -(Real.log (weight k) / (d : ℝ)) ≤ V xmax + envelope := by
    dsimp [weight, V, envelope]
    linarith
  have hweightkPos := hweightPos k hk
  rw [BirthDeathHitting.upwardTerm,
    Real.log_div hprefixPos.ne'
      (mul_ne_zero hbirthPos.ne' hweightkPos.ne'),
    Real.log_mul hbirthPos.ne' hweightkPos.ne', sub_div, add_div]
  unfold collectiveUpwardTermError
  dsimp [prefixSum, weight, V, envelope] at hprefixUpper hweightNeg ⊢
  linarith

/-- The exact upward birth--death hitting sum between canonical lattice
approximations has the quasipotential barrier exponent.  The target is one
lattice step to the right of the floor barrier so that the barrier summand is
included exactly. -/
theorem collective_upwardHittingFormula_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xmin xmax) xmax) :
    Tendsto (fun n => Real.log (BirthDeathHitting.upwardHittingFormula
      (collectiveBirth (n + 1) mu r a m)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (latticeCeilIndex n xmin)
      (Renewal.StationaryLDP.latticeIndex n xmax + 1)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let lower : ℕ → ℕ := fun n => latticeCeilIndex n xmin
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  let states : ℕ → Finset ℕ := fun n => Finset.Icc (lower n) (upper n)
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let term : ℕ → ℕ → ℝ := fun n k => BirthDeathHitting.upwardTerm
    (collectiveBirth (n + 1) mu r a m) (weight n) k
  let error : ℕ → ℝ := fun n =>
    collectiveUpwardTermError (n + 1) mu r a xmax m
  let barrier := collectiveQuasipotential r a m xmax -
    collectiveQuasipotential r a m xmin
  have hxmax0 : 0 ≤ xmax := hxmin0.trans hxx.le
  have hupperIndex : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hxmax0 hxmax1.le
  have hupperDensity : ∀ n, (upper n : ℝ) / (n + 1 : ℝ) ≤ xmax := by
    intro n
    have hfloor : ((upper n : ℕ) : ℝ) ≤ xmax * (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg hxmax0 (by positivity))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hfloor
  have hwitnessMem : ∀ᶠ n in atTop, upper n ∈ states n := by
    have hdensityLt := (tendsto_latticeCeilDensity xmin hxmin0).eventually_lt
      (Renewal.StationaryLDP.tendsto_latticeDensity xmax hxmax0) hxx
    filter_upwards [hdensityLt] with n hn
    apply Finset.mem_Icc.mpr
    refine ⟨?_, le_rfl⟩
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have htermPos : ∀ n k, k ∈ states n → 0 < term n k := by
    intro n k hk
    have hkBounds := Finset.mem_Icc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkdensity : (k : ℝ) / (n + 1 : ℝ) ≤ xmax := by
      have hkUpperReal : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2
      exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
        hkUpperReal).trans (hupperDensity n)
    have hrate := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m k hmu hr ha.le hkd
      (by simpa [Nat.cast_add, Nat.cast_one] using hkdensity) hxmax1
    have hbirthPos : 0 < collectiveBirth (n + 1) mu r a m k :=
      hrate.1.trans_le hrate.2.1
    have hweightPos : 0 < weight n k :=
      collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le hkd
    have hprefixPos : 0 < BirthDeathHitting.prefixWeight (weight n) k := by
      unfold BirthDeathHitting.prefixWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (collective_weight_pos (n + 1) mu r a m l hmu.ne' hr ha.le
          ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hkd)).le
      · exact ⟨0, by simp, by simp [weight, BirthDeathPotential.weight]⟩
    exact div_pos hprefixPos (mul_pos hbirthPos hweightPos)
  have htermUpper : ∀ᶠ n in atTop, ∀ k ∈ states n,
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n := by
    apply Filter.Eventually.of_forall
    intro n k hk
    have hkBounds := Finset.mem_Icc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkmin : xmin ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hceil : xmin * (n + 1 : ℝ) ≤ (lower n : ℝ) := Nat.le_ceil _
      have hlk : (lower n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkBounds.1
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (hceil.trans hlk)
    have hkmax : (k : ℝ) / (n + 1 : ℝ) ≤ xmax := by
      have hku : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2
      exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
        hku).trans (hupperDensity n)
    simpa [term, error, barrier, Nat.cast_add, Nat.cast_one] using
      collective_upwardTerm_log_upper (n + 1) (by omega) mu r a m k xmin xmax
        hmu hr ha hxmax1 hkd
        (by simpa [Nat.cast_add, Nat.cast_one] using hkmin)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkmax) hmin hmax
  have hcard : ∀ n, (states n).card ≤ n + 2 := by
    intro n
    calc
      (states n).card ≤ (Finset.range (n + 2)).card := by
        apply Finset.card_le_card
        intro k hk
        have hku := (Finset.mem_Icc.mp hk).2.trans (hupperIndex n)
        simp only [Finset.mem_range]
        omega
      _ = n + 2 := Finset.card_range _
  have hsum := finite_sum_exponent_of_eventual_witness_and_upper
    states term upper barrier error
    (by simpa [error] using
      (tendsto_collectiveUpwardTermError mu r a xmax m hmu hr hxmax1))
    htermPos hwitnessMem
    (by simpa [term, weight, upper, barrier] using
      (collective_upwardTerm_exponent mu r a m xmin xmax hmu hr ha
        hxmin0 hxx.le hxmax1 hmin))
    htermUpper hcard
  simpa [BirthDeathHitting.upwardHittingFormula, states, term, weight,
    lower, upper, Finset.Ico_add_one_right_eq_Icc] using hsum

/-- Operational CTMC version of the low-well-to-barrier exponent.  The
finite-chain expectation is identified with the exact upward sum by the
constructed first-step semantics and uniqueness theorem. -/
theorem collective_upward_meanHittingTime_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xmin xmax) xmax) :
    Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
      (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu hr ha.le)
      (Renewal.StationaryLDP.latticeIndex n xmax + 1)
      (latticeCeilIndex n xmin)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let lower : ℕ → ℕ := fun n => latticeCeilIndex n xmin
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  have hxmax0 : 0 ≤ xmax := hxmin0.trans hxx.le
  have hlowerValid : ∀ n, lower n ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hxmin1 : xmin ≤ 1 := hxx.le.trans hxmax1.le
    have hmul : xmin * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hxmin1 hn
    calc
      lower n = ⌈xmin * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  have htargetValid : ∀ n, upper n + 1 ≤ n + 1 := by
    intro n
    have hnReal : (0 : ℝ) < n + 1 := by positivity
    have hfloor : ((upper n : ℕ) : ℝ) ≤ xmax * (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg hxmax0 hnReal.le)
    have hstrict : xmax * (n + 1 : ℝ) < (n + 1 : ℝ) := by
      nlinarith
    have hcast : (upper n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      norm_num [Nat.cast_add, Nat.cast_one]
      exact hfloor.trans_lt hstrict
    have hnat : upper n < n + 1 := by exact_mod_cast hcast
    omega
  have horder : ∀ᶠ n in atTop, lower n ≤ upper n + 1 := by
    have hdensityLt := (tendsto_latticeCeilDensity xmin hxmin0).eventually_lt
      (Renewal.StationaryLDP.tendsto_latticeDensity xmax hxmax0) hxx
    filter_upwards [hdensityLt] with n hn
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    have hnat : lower n < upper n := by exact_mod_cast hcast
    omega
  have hformula := collective_upwardHittingFormula_exponent
    mu r a m xmin xmax hmu hr ha hxmin0 hxx hxmax1 hmin hmax
  apply hformula.congr'
  filter_upwards [horder] with n hn
  have hsem := (Renewal.FiniteCTMC.collective_meanHittingTime_formulas
    (n + 1) (by omega) mu r a m (upper n + 1) (lower n)
    hmu hr ha.le (htargetValid n) (hlowerValid n)).1 hn
  simp only [lower, upper] at hsem ⊢
  rw [hsem]

/-- Exact exponent for the manuscript's floor-to-floor upward hitting sum. -/
theorem collective_upwardFloorHittingFormula_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xmin xmax) xmax)
    (hbarrier : 0 < collectiveQuasipotential r a m xmax -
      collectiveQuasipotential r a m xmin) :
    Tendsto (fun n => Real.log (BirthDeathHitting.upwardHittingFormula
      (collectiveBirth (n + 1) mu r a m)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (Renewal.StationaryLDP.latticeIndex n xmin)
      (Renewal.StationaryLDP.latticeIndex n xmax)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let lower : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmin
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  let witness : ℕ → ℕ := fun n => upper n - 1
  let states : ℕ → Finset ℕ := fun n => Finset.Ico (lower n) (upper n)
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let term : ℕ → ℕ → ℝ := fun n k => BirthDeathHitting.upwardTerm
    (collectiveBirth (n + 1) mu r a m) (weight n) k
  let lowerValue : ℕ → ℝ := fun n => Real.log (term n (lower n)) / (n + 1 : ℝ)
  let baseError : ℕ → ℝ := fun n => collectiveUpwardTermError (n + 1) mu r a xmax m
  let error : ℕ → ℝ := fun n => baseError n + |lowerValue n|
  let barrier := collectiveQuasipotential r a m xmax -
    collectiveQuasipotential r a m xmin
  have hxmin1 : xmin < 1 := hxx.trans hxmax1
  have hxmax0 : 0 < xmax := lt_of_le_of_lt hxmin0 hxx
  have hupperIndex : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hxmax0.le hxmax1.le
  have hupperDensity : ∀ n, (upper n : ℝ) / (n + 1 : ℝ) ≤ xmax := by
    intro n
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
      (Nat.floor_le (mul_nonneg hxmax0.le (by positivity)))
  have hwitnessMem : ∀ᶠ n in atTop, witness n ∈ states n := by
    have hdensityLt :=
      (Renewal.StationaryLDP.tendsto_latticeDensity xmin hxmin0).eventually_lt
        (tendsto_latticeFloorPredDensity xmax hxmax0) hxx
    filter_upwards [hdensityLt] with n hn
    have hcast : (lower n : ℝ) < (witness n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    have hnat : lower n < witness n := by exact_mod_cast hcast
    have hwitnessPos : 0 < witness n := Nat.zero_le (lower n) |>.trans_lt hnat
    have hupperPos : 0 < upper n := hwitnessPos.trans_le (by
      dsimp [witness]
      exact Nat.sub_le _ _)
    apply Finset.mem_Ico.mpr
    refine ⟨hnat.le, ?_⟩
    change upper n - 1 < upper n
    omega
  have htermPos : ∀ n k, k ∈ states n → 0 < term n k := by
    intro n k hk
    have hkBounds := Finset.mem_Ico.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.le.trans (hupperIndex n)
    have hkdensity : (k : ℝ) / (n + 1 : ℝ) ≤ xmax := by
      have hku : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2.le
      exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2 hku).trans
        (hupperDensity n)
    have hbirth := collectiveBirth_linear_bounds (n + 1) (by omega)
      mu r a xmax m k hmu hr ha.le hkd
      (by simpa [Nat.cast_add, Nat.cast_one] using hkdensity) hxmax1
    have hweight := collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le hkd
    have hprefix : 0 < BirthDeathHitting.prefixWeight (weight n) k := by
      unfold BirthDeathHitting.prefixWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (collective_weight_pos (n + 1) mu r a m l hmu.ne' hr ha.le
          ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hkd)).le
      · exact ⟨0, by simp, by simp [weight, BirthDeathPotential.weight]⟩
    exact div_pos hprefix (mul_pos (hbirth.1.trans_le hbirth.2.1) hweight)
  have hminSelf : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmin) xmin := by
    intro y hy
    exact hmin ⟨hy.1, hy.2.trans hxx.le⟩
  have hlowerValue : Tendsto lowerValue atTop (𝓝 0) := by
    simpa [lowerValue, term, weight, lower] using
      (collective_upwardTerm_exponent mu r a m xmin xmin hmu hr ha
        hxmin0 le_rfl hxmin1 hminSelf)
  have hbaseError : Tendsto baseError atTop (𝓝 0) := by
    simpa [baseError] using
      tendsto_collectiveUpwardTermError mu r a xmax m hmu hr hxmax1
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa [error] using hbaseError.add hlowerValue.abs
  have hbarrierNonneg : ∀ᶠ n in atTop, 0 ≤ barrier + baseError n := by
    have hlimit : Tendsto (fun n => barrier + baseError n) atTop (𝓝 barrier) := by
      simpa using tendsto_const_nhds.add hbaseError
    exact (hlimit.eventually (Ioi_mem_nhds (by simpa [barrier] using hbarrier))).mono
      (fun _ h => h.le)
  have htermUpper : ∀ᶠ n in atTop, ∀ k ∈ states n,
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n := by
    filter_upwards [hbarrierNonneg] with n hnonneg
    intro k hk
    rcases eq_or_ne k (lower n) with rfl | hne
    · dsimp [error, lowerValue]
      exact (le_abs_self (Real.log (term n (lower n)) / (n + 1 : ℝ))).trans
        (by linarith)
    · have hkBounds := Finset.mem_Ico.mp hk
      have hlowerSucc : lower n + 1 ≤ k := by omega
      have hkmin : xmin ≤ (k : ℝ) / (n + 1 : ℝ) := by
        have hfloorSucc : xmin * (n + 1 : ℝ) < ((lower n + 1 : ℕ) : ℝ) := by
          simpa [lower] using Nat.lt_floor_add_one (xmin * (n + 1 : ℝ))
        have hcast : ((lower n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlowerSucc
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (hfloorSucc.le.trans hcast)
      have hkmax : (k : ℝ) / (n + 1 : ℝ) ≤ xmax := by
        have hcast : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2.le
        exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2 hcast).trans
          (hupperDensity n)
      have hkd : k ≤ n + 1 := hkBounds.2.le.trans (hupperIndex n)
      have hb := collective_upwardTerm_log_upper (n + 1) (by omega)
        mu r a m k xmin xmax hmu hr ha hxmax1 hkd
        (by simpa [Nat.cast_add, Nat.cast_one] using hkmin)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkmax) hmin hmax
      have hb' : Real.log (BirthDeathHitting.upwardTerm
          (collectiveBirth (n + 1) mu r a m)
          (BirthDeathPotential.weight
            (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)) k) /
            (n + 1 : ℝ) ≤ barrier + baseError n := by
        simpa [barrier, baseError, Nat.cast_add, Nat.cast_one] using hb
      change Real.log (BirthDeathHitting.upwardTerm
          (collectiveBirth (n + 1) mu r a m)
          (BirthDeathPotential.weight
            (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu)) k) /
            (n + 1 : ℝ) ≤ barrier + (baseError n + |lowerValue n|)
      linarith [abs_nonneg (lowerValue n)]
  have hcard : ∀ n, (states n).card ≤ n + 2 := by
    intro n
    calc
      (states n).card ≤ (Finset.range (n + 2)).card := by
        apply Finset.card_le_card
        intro k hk
        have hku := (Finset.mem_Ico.mp hk).2.le.trans (hupperIndex n)
        simp only [Finset.mem_range]
        omega
      _ = n + 2 := Finset.card_range _
  have hsum := finite_sum_exponent_of_eventual_witness_and_upper
    states term witness barrier error herror htermPos hwitnessMem
    (by simpa [term, weight, witness, upper, barrier] using
      (collective_upwardFloorPredTerm_exponent mu r a m xmin xmax
        hmu hr ha hxmin0 hxx hxmax1 hmin))
    htermUpper hcard
  simpa [BirthDeathHitting.upwardHittingFormula, states, term, weight,
    lower, upper, barrier] using hsum

/-- Operational CTMC exponent with exactly the manuscript's floor phase
indices. -/
theorem collective_upwardFloor_meanHittingTime_exponent
    (mu r a : ℝ) (m : ℕ) (xmin xmax : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hxmin0 : 0 ≤ xmin) (hxx : xmin < xmax) (hxmax1 : xmax < 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) xmax) xmin)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xmin xmax) xmax)
    (hbarrier : 0 < collectiveQuasipotential r a m xmax -
      collectiveQuasipotential r a m xmin) :
    Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
      (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu hr ha.le)
      (Renewal.StationaryLDP.latticeIndex n xmax)
      (Renewal.StationaryLDP.latticeIndex n xmin)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xmax -
        collectiveQuasipotential r a m xmin)) := by
  let lower : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmin
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xmax
  have hxmin1 : xmin ≤ 1 := (hxx.trans hxmax1).le
  have hxmax0 : 0 ≤ xmax := hxmin0.trans hxx.le
  have hlowerValid : ∀ n, lower n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hxmin0 hxmin1
  have hupperValid : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hxmax0 hxmax1.le
  have horder : ∀ᶠ n in atTop, lower n ≤ upper n := by
    have hdensityLt :=
      (Renewal.StationaryLDP.tendsto_latticeDensity xmin hxmin0).eventually_lt
        (Renewal.StationaryLDP.tendsto_latticeDensity xmax hxmax0) hxx
    filter_upwards [hdensityLt] with n hn
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have hformula := collective_upwardFloorHittingFormula_exponent
    mu r a m xmin xmax hmu hr ha hxmin0 hxx hxmax1 hmin hmax hbarrier
  apply hformula.congr'
  filter_upwards [horder] with n hn
  have hsem := (Renewal.FiniteCTMC.collective_meanHittingTime_formulas
    (n + 1) (by omega) mu r a m (upper n) (lower n) hmu hr ha.le
      (hupperValid n) (hlowerValid n)).1 hn
  simp only [lower, upper] at hsem ⊢
  rw [hsem]

/-- Explicit finite-size error in the upper bound for collective downward
hitting-time summands. -/
noncomputable def collectiveDownwardTermError
    (d : ℕ) (mu a xbarrier : ℝ) (m : ℕ) : ℝ :=
  2 * collectiveApproximationEnvelope d a m +
    Real.log (d + 1 : ℝ) / (d : ℝ) -
    Real.log (mu * xbarrier * (d : ℝ)) / (d : ℝ)

theorem tendsto_collectiveDownwardTermError
    (mu a xbarrier : ℝ) (m : ℕ)
    (hmu : 0 < mu) (hbarrier : 0 < xbarrier) :
    Tendsto (fun n => collectiveDownwardTermError (n + 1) mu a xbarrier m)
      atTop (𝓝 0) := by
  have henvelope := (tendsto_collectiveApproximationEnvelope a m).const_mul 2
  have hcard := Renewal.StationaryLDP.tendsto_log_lattice_card_div
  have hlinear := tendsto_log_linear_div (mu * xbarrier) (mul_pos hmu hbarrier)
  convert (henvelope.add hcard).sub hlinear using 1
  · funext n
    unfold collectiveDownwardTermError
    norm_num [Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  · norm_num

/-- Uniform finite-size upper bound for every downward hitting summand
between the upper well and the intervening barrier. -/
theorem collective_downwardTerm_log_upper
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m k : ℕ)
    (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hk : k ≤ d)
    (hkbarrier : xbarrier ≤ (k : ℝ) / (d : ℝ))
    (hkwell : (k : ℝ) / (d : ℝ) ≤ xwell)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier xwell) xbarrier) :
    Real.log (BirthDeathHitting.downwardTerm
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu)) d k) / (d : ℝ) ≤
      collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell +
        collectiveDownwardTermError d mu a xbarrier m := by
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  let weight : ℕ → ℝ := BirthDeathPotential.weight
    (collectiveBirth d mu r a m) (collectiveDeath mu)
  let envelope : ℝ := collectiveApproximationEnvelope d a m
  let tailSum : ℝ := BirthDeathHitting.tailWeight weight d k
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hweightPos : ∀ l, l ≤ d → 0 < weight l := by
    intro l hl
    exact collective_weight_pos d mu r a m l hmu.ne' hr ha.le hl
  have htailPos : 0 < tailSum := by
    unfold tailSum BirthDeathHitting.tailWeight
    apply Finset.sum_pos'
    · intro l hl
      exact (hweightPos l (Finset.mem_Icc.mp hl).2).le
    · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hweightPos k hk⟩
  have htailUpper : Real.log tailSum / (d : ℝ) ≤
      -V xwell + envelope + Real.log (d + 1 : ℝ) / (d : ℝ) := by
    have hfinite := Renewal.StationaryLDP.finite_log_sum_bounds
      (Finset.Icc k d) weight (d : ℝ)
      (Real.log (weight k) / (d : ℝ)) (-V xwell + envelope) hdReal
      (by intro l hl; exact hweightPos l (Finset.mem_Icc.mp hl).2)
      (by
        intro l hl
        have hlBounds := Finset.mem_Icc.mp hl
        have hb := normalized_log_weight_uniform_bound d hd mu r a m l
          hmu.ne' hr ha.le hlBounds.2
        rw [scaledCollectivePotential_eq_quasipotential
          d l hd hlBounds.2 r a m] at hb
        have habs := (abs_le.mp hb).2
        have hldensity : xbarrier ≤ (l : ℝ) / (d : ℝ) := by
          have hkl : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlBounds.1
          exact hkbarrier.trans
            ((div_le_div_iff_of_pos_right hdReal).2 hkl)
        have hVmin : V xwell ≤ V ((l : ℝ) / (d : ℝ)) :=
          hmin ⟨hldensity, (div_le_one hdReal).2 (by exact_mod_cast hlBounds.2)⟩
        dsimp [weight, V, envelope]
        linarith)
      ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, le_rfl⟩
    have hcard : (Finset.Icc k d).card ≤ d + 1 := by
      calc
        (Finset.Icc k d).card ≤ (Finset.range (d + 1)).card := by
          apply Finset.card_le_card
          intro l hl
          simpa using Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2
        _ = d + 1 := Finset.card_range _
    have hlogCard : Real.log ((Finset.Icc k d).card : ℝ) / (d : ℝ) ≤
        Real.log (d + 1 : ℝ) / (d : ℝ) := by
      apply (div_le_div_iff_of_pos_right hdReal).2
      apply Real.log_le_log (by
        exact_mod_cast Finset.card_pos.mpr ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)
      exact_mod_cast hcard
    change Real.log (∑ l ∈ Finset.Icc k d, weight l) / (d : ℝ) ≤
      -V xwell + envelope + Real.log (d + 1 : ℝ) / (d : ℝ)
    linarith [hfinite.2, hlogCard]
  have hdeathBounds := collectiveDeath_linear_bounds d hd mu xbarrier k
    hmu hbarrier0 hkbarrier hk
  have hdeathPos : 0 < collectiveDeath mu k :=
    hdeathBounds.1.trans_le hdeathBounds.2.1
  have hdeathLog := Real.log_le_log hdeathBounds.1 hdeathBounds.2.1
  have hdeathLower : Real.log (mu * xbarrier * (d : ℝ)) / (d : ℝ) ≤
      Real.log (collectiveDeath mu k) / (d : ℝ) := by
    apply (div_le_div_iff_of_pos_right hdReal).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdeathLog
  have hb := normalized_log_weight_uniform_bound d hd mu r a m k
    hmu.ne' hr ha.le hk
  rw [scaledCollectivePotential_eq_quasipotential d k hd hk r a m] at hb
  have hweightLower := (abs_le.mp hb).1
  have hkVmax : V ((k : ℝ) / (d : ℝ)) ≤ V xbarrier :=
    hmax ⟨hkbarrier, hkwell⟩
  have hweightNeg : -(Real.log (weight k) / (d : ℝ)) ≤
      V xbarrier + envelope := by
    dsimp [weight, V, envelope]
    linarith
  have hweightkPos := hweightPos k hk
  rw [BirthDeathHitting.downwardTerm,
    Real.log_div htailPos.ne'
      (mul_ne_zero hdeathPos.ne' hweightkPos.ne'),
    Real.log_mul hdeathPos.ne' hweightkPos.ne', sub_div, add_div]
  unfold collectiveDownwardTermError
  dsimp [tailSum, weight, V, envelope] at htailUpper hweightNeg ⊢
  linarith

/-- Exact downward hitting-sum exponent from the upper well to the barrier.
The target is one lattice step left of the ceiling barrier so that the
barrier summand is included exactly. -/
theorem collective_downwardHittingFormula_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier < xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier xwell) xbarrier) :
    Tendsto (fun n => Real.log (BirthDeathHitting.downwardHittingFormula
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (Renewal.StationaryLDP.latticeIndex n xwell)
      (latticeCeilIndex n xbarrier - 1)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let lower : ℕ → ℕ := fun n => latticeCeilIndex n xbarrier
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xwell
  let states : ℕ → Finset ℕ := fun n => Finset.Icc (lower n) (upper n)
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let term : ℕ → ℕ → ℝ := fun n k => BirthDeathHitting.downwardTerm
    (collectiveDeath mu) (weight n) (n + 1) k
  let error : ℕ → ℝ := fun n =>
    collectiveDownwardTermError (n + 1) mu a xbarrier m
  let barrier := collectiveQuasipotential r a m xbarrier -
    collectiveQuasipotential r a m xwell
  have hwell0 : 0 ≤ xwell := hbarrier0.le.trans hxx.le
  have hupperIndex : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hwell0 hwell1
  have hupperDensity : ∀ n, (upper n : ℝ) / (n + 1 : ℝ) ≤ xwell := by
    intro n
    have hfloor : ((upper n : ℕ) : ℝ) ≤ xwell * (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg hwell0 (by positivity))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hfloor
  have hwitnessMem : ∀ᶠ n in atTop, lower n ∈ states n := by
    have hdensityLt := (tendsto_latticeCeilDensity xbarrier hbarrier0.le).eventually_lt
      (Renewal.StationaryLDP.tendsto_latticeDensity xwell hwell0) hxx
    filter_upwards [hdensityLt] with n hn
    apply Finset.mem_Icc.mpr
    refine ⟨le_rfl, ?_⟩
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have htermPos : ∀ n k, k ∈ states n → 0 < term n k := by
    intro n k hk
    have hkBounds := Finset.mem_Icc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkbarrier : xbarrier ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hceil : xbarrier * (n + 1 : ℝ) ≤ (lower n : ℝ) := Nat.le_ceil _
      have hlk : (lower n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkBounds.1
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (hceil.trans hlk)
    have hdeathBounds := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xbarrier k hmu hbarrier0
      (by simpa [Nat.cast_add, Nat.cast_one] using hkbarrier) hkd
    have hdeathPos : 0 < collectiveDeath mu k :=
      hdeathBounds.1.trans_le hdeathBounds.2.1
    have hweightPos : 0 < weight n k :=
      collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le hkd
    have htailPos : 0 < BirthDeathHitting.tailWeight (weight n) (n + 1) k := by
      unfold BirthDeathHitting.tailWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (collective_weight_pos (n + 1) mu r a m l hmu.ne' hr ha.le
          (Finset.mem_Icc.mp hl).2).le
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkd⟩, hweightPos⟩
    exact div_pos htailPos (mul_pos hdeathPos hweightPos)
  have htermUpper : ∀ᶠ n in atTop, ∀ k ∈ states n,
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n := by
    apply Filter.Eventually.of_forall
    intro n k hk
    have hkBounds := Finset.mem_Icc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkbarrier : xbarrier ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hceil : xbarrier * (n + 1 : ℝ) ≤ (lower n : ℝ) := Nat.le_ceil _
      have hlk : (lower n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkBounds.1
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (hceil.trans hlk)
    have hkwell : (k : ℝ) / (n + 1 : ℝ) ≤ xwell := by
      have hku : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2
      exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
        hku).trans (hupperDensity n)
    simpa [term, error, barrier, Nat.cast_add, Nat.cast_one] using
      collective_downwardTerm_log_upper (n + 1) (by omega) mu r a m k
        xbarrier xwell hmu hr ha hbarrier0 hkd
        (by simpa [Nat.cast_add, Nat.cast_one] using hkbarrier)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkwell) hmin hmax
  have hcard : ∀ n, (states n).card ≤ n + 2 := by
    intro n
    calc
      (states n).card ≤ (Finset.range (n + 2)).card := by
        apply Finset.card_le_card
        intro k hk
        have hku := (Finset.mem_Icc.mp hk).2.trans (hupperIndex n)
        simp only [Finset.mem_range]
        omega
      _ = n + 2 := Finset.card_range _
  have hsum := finite_sum_exponent_of_eventual_witness_and_upper
    states term lower barrier error
    (by simpa [error] using
      (tendsto_collectiveDownwardTermError mu a xbarrier m hmu hbarrier0))
    htermPos hwitnessMem
    (by simpa [term, weight, lower, barrier] using
      (collective_downwardTerm_exponent mu r a m xbarrier xwell
        hmu hr ha hbarrier0 hxx.le hwell1 hmin))
    htermUpper hcard
  have heq : (fun n => BirthDeathHitting.downwardHittingFormula
      (collectiveDeath mu) (weight n) (n + 1) (upper n) (lower n - 1)) =
      fun n => ∑ k ∈ states n, term n k := by
    funext n
    have hlowerPos : 0 < lower n := by
      unfold lower latticeCeilIndex
      rw [Nat.ceil_pos]
      positivity
    have hnotmin : ¬IsMin (lower n) := not_isMin_iff.mpr
      ⟨lower n - 1, Nat.sub_lt hlowerPos (by omega)⟩
    unfold BirthDeathHitting.downwardHittingFormula
    rw [Finset.Ioc_sub_one_left_eq_Icc_of_not_isMin hnotmin (upper n)]
  have hformulaEq : (fun n => BirthDeathHitting.downwardHittingFormula
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (Renewal.StationaryLDP.latticeIndex n xwell)
      (latticeCeilIndex n xbarrier - 1)) =
      fun n => ∑ k ∈ states n, term n k := by
    simpa [weight, lower, upper] using heq
  apply Filter.Tendsto.congr'
    (Filter.Eventually.of_forall fun n => by rw [congrFun hformulaEq n])
  simpa [barrier] using hsum

/-- Operational finite-CTMC high-well-to-barrier switching exponent. -/
theorem collective_downward_meanHittingTime_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier < xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier xwell) xbarrier) :
    Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
      (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu hr ha.le)
      (latticeCeilIndex n xbarrier - 1)
      (Renewal.StationaryLDP.latticeIndex n xwell)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let lower : ℕ → ℕ := fun n => latticeCeilIndex n xbarrier
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xwell
  have hwell0 : 0 ≤ xwell := hbarrier0.le.trans hxx.le
  have hupperValid : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hwell0 hwell1
  have hlowerValid : ∀ n, lower n ≤ n + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hbarrier1 : xbarrier ≤ 1 := hxx.le.trans hwell1
    have hmul : xbarrier * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hbarrier1 hn
    calc
      lower n = ⌈xbarrier * (n + 1 : ℝ)⌉₊ := rfl
      _ ≤ ⌈((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_mono hmul
      _ = n + 1 := Nat.ceil_natCast _
  have horder : ∀ᶠ n in atTop, lower n - 1 ≤ upper n := by
    have hdensityLt := (tendsto_latticeCeilDensity xbarrier hbarrier0.le).eventually_lt
      (Renewal.StationaryLDP.tendsto_latticeDensity xwell hwell0) hxx
    filter_upwards [hdensityLt] with n hn
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    have hnat : lower n < upper n := by exact_mod_cast hcast
    omega
  have hformula := collective_downwardHittingFormula_exponent
    mu r a m xbarrier xwell hmu hr ha hbarrier0 hxx hwell1 hmin hmax
  apply hformula.congr'
  filter_upwards [horder] with n hn
  have hsem := (Renewal.FiniteCTMC.collective_meanHittingTime_formulas
    (n + 1) (by omega) mu r a m (lower n - 1) (upper n)
    hmu hr ha.le ((Nat.sub_le (lower n) 1).trans (hlowerValid n))
      (hupperValid n)).2 hn
  simp only [lower, upper] at hsem ⊢
  rw [hsem]

/-- Exact exponent for the manuscript's floor-to-floor downward hitting sum. -/
theorem collective_downwardFloorHittingFormula_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier < xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier xwell) xbarrier) :
    Tendsto (fun n => Real.log (BirthDeathHitting.downwardHittingFormula
      (collectiveDeath mu)
      (BirthDeathPotential.weight
        (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu))
      (n + 1) (Renewal.StationaryLDP.latticeIndex n xwell)
      (Renewal.StationaryLDP.latticeIndex n xbarrier)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let lower : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xbarrier
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xwell
  let witness : ℕ → ℕ := fun n => lower n + 1
  let states : ℕ → Finset ℕ := fun n => Finset.Ioc (lower n) (upper n)
  let weight : ℕ → ℕ → ℝ := fun n k => BirthDeathPotential.weight
    (collectiveBirth (n + 1) mu r a m) (collectiveDeath mu) k
  let term : ℕ → ℕ → ℝ := fun n k => BirthDeathHitting.downwardTerm
    (collectiveDeath mu) (weight n) (n + 1) k
  let error : ℕ → ℝ := fun n =>
    collectiveDownwardTermError (n + 1) mu a xbarrier m
  let barrier := collectiveQuasipotential r a m xbarrier -
    collectiveQuasipotential r a m xwell
  have hwell0 : 0 ≤ xwell := hbarrier0.le.trans hxx.le
  have hupperIndex : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hwell0 hwell1
  have hupperDensity : ∀ n, (upper n : ℝ) / (n + 1 : ℝ) ≤ xwell := by
    intro n
    have hfloor : ((upper n : ℕ) : ℝ) ≤ xwell * (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg hwell0 (by positivity))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 hfloor
  have hwitnessMem : ∀ᶠ n in atTop, witness n ∈ states n := by
    have hdensityLt := (tendsto_latticeFloorSuccDensity xbarrier hbarrier0.le).eventually_lt
      (Renewal.StationaryLDP.tendsto_latticeDensity xwell hwell0) hxx
    filter_upwards [hdensityLt] with n hn
    apply Finset.mem_Ioc.mpr
    refine ⟨by simp [witness], ?_⟩
    have hcast : (witness n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have htermPos : ∀ n k, k ∈ states n → 0 < term n k := by
    intro n k hk
    have hkBounds := Finset.mem_Ioc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkbarrier : xbarrier ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hfloorSucc : xbarrier * (n + 1 : ℝ) < ((lower n + 1 : ℕ) : ℝ) := by
        simpa [lower] using Nat.lt_floor_add_one (xbarrier * (n + 1 : ℝ))
      have hlk : ((lower n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show lower n + 1 ≤ k by omega)
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
        (hfloorSucc.le.trans hlk)
    have hdeathBounds := collectiveDeath_linear_bounds (n + 1) (by omega)
      mu xbarrier k hmu hbarrier0
      (by simpa [Nat.cast_add, Nat.cast_one] using hkbarrier) hkd
    have hdeathPos : 0 < collectiveDeath mu k :=
      hdeathBounds.1.trans_le hdeathBounds.2.1
    have hweightPos : 0 < weight n k :=
      collective_weight_pos (n + 1) mu r a m k hmu.ne' hr ha.le hkd
    have htailPos : 0 < BirthDeathHitting.tailWeight (weight n) (n + 1) k := by
      unfold BirthDeathHitting.tailWeight
      apply Finset.sum_pos'
      · intro l hl
        exact (collective_weight_pos (n + 1) mu r a m l hmu.ne' hr ha.le
          (Finset.mem_Icc.mp hl).2).le
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkd⟩, hweightPos⟩
    exact div_pos htailPos (mul_pos hdeathPos hweightPos)
  have htermUpper : ∀ᶠ n in atTop, ∀ k ∈ states n,
      Real.log (term n k) / (n + 1 : ℝ) ≤ barrier + error n := by
    apply Filter.Eventually.of_forall
    intro n k hk
    have hkBounds := Finset.mem_Ioc.mp hk
    have hkd : k ≤ n + 1 := hkBounds.2.trans (hupperIndex n)
    have hkbarrier : xbarrier ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hfloorSucc : xbarrier * (n + 1 : ℝ) < ((lower n + 1 : ℕ) : ℝ) := by
        simpa [lower] using Nat.lt_floor_add_one (xbarrier * (n + 1 : ℝ))
      have hlk : ((lower n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show lower n + 1 ≤ k by omega)
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
        (hfloorSucc.le.trans hlk)
    have hkwell : (k : ℝ) / (n + 1 : ℝ) ≤ xwell := by
      have hku : (k : ℝ) ≤ (upper n : ℝ) := by exact_mod_cast hkBounds.2
      exact ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
        hku).trans (hupperDensity n)
    simpa [term, error, barrier, Nat.cast_add, Nat.cast_one] using
      collective_downwardTerm_log_upper (n + 1) (by omega) mu r a m k
        xbarrier xwell hmu hr ha hbarrier0 hkd
        (by simpa [Nat.cast_add, Nat.cast_one] using hkbarrier)
        (by simpa [Nat.cast_add, Nat.cast_one] using hkwell) hmin hmax
  have hcard : ∀ n, (states n).card ≤ n + 2 := by
    intro n
    calc
      (states n).card ≤ (Finset.range (n + 2)).card := by
        apply Finset.card_le_card
        intro k hk
        have hku := (Finset.mem_Ioc.mp hk).2.trans (hupperIndex n)
        simp only [Finset.mem_range]
        omega
      _ = n + 2 := Finset.card_range _
  have hsum := finite_sum_exponent_of_eventual_witness_and_upper
    states term witness barrier error
    (by simpa [error] using
      (tendsto_collectiveDownwardTermError mu a xbarrier m hmu hbarrier0))
    htermPos hwitnessMem
    (by simpa [term, weight, witness, lower, barrier] using
      (collective_downwardFloorSuccTerm_exponent mu r a m xbarrier xwell
        hmu hr ha hbarrier0 hxx hwell1 hmin))
    htermUpper hcard
  simpa [BirthDeathHitting.downwardHittingFormula, states, term, weight,
    lower, upper, barrier] using hsum

/-- Operational CTMC exponent with exactly the manuscript's floor phase
indices for the high-well-to-barrier passage. -/
theorem collective_downwardFloor_meanHittingTime_exponent
    (mu r a : ℝ) (m : ℕ) (xbarrier xwell : ℝ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 < a)
    (hbarrier0 : 0 < xbarrier) (hxx : xbarrier < xwell)
    (hwell1 : xwell ≤ 1)
    (hmin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier (1 : ℝ)) xwell)
    (hmax : IsMaxOn (collectiveQuasipotential r a m)
      (Set.Icc xbarrier xwell) xbarrier) :
    Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
      (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu hr ha.le)
      (Renewal.StationaryLDP.latticeIndex n xbarrier)
      (Renewal.StationaryLDP.latticeIndex n xwell)) / (n + 1 : ℝ))
      atTop (𝓝 (collectiveQuasipotential r a m xbarrier -
        collectiveQuasipotential r a m xwell)) := by
  let lower : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xbarrier
  let upper : ℕ → ℕ := fun n => Renewal.StationaryLDP.latticeIndex n xwell
  have hbarrier1 : xbarrier ≤ 1 := hxx.le.trans hwell1
  have hwell0 : 0 ≤ xwell := hbarrier0.le.trans hxx.le
  have hlowerValid : ∀ n, lower n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hbarrier0.le hbarrier1
  have hupperValid : ∀ n, upper n ≤ n + 1 := fun n =>
    Renewal.StationaryLDP.latticeIndex_le n hwell0 hwell1
  have horder : ∀ᶠ n in atTop, lower n ≤ upper n := by
    have hdensityLt :=
      (Renewal.StationaryLDP.tendsto_latticeDensity xbarrier hbarrier0.le).eventually_lt
        (Renewal.StationaryLDP.tendsto_latticeDensity xwell hwell0) hxx
    filter_upwards [hdensityLt] with n hn
    have hcast : (lower n : ℝ) < (upper n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
    exact (by exact_mod_cast hcast.le)
  have hformula := collective_downwardFloorHittingFormula_exponent
    mu r a m xbarrier xwell hmu hr ha hbarrier0 hxx hwell1 hmin hmax
  apply hformula.congr'
  filter_upwards [horder] with n hn
  have hsem := (Renewal.FiniteCTMC.collective_meanHittingTime_formulas
    (n + 1) (by omega) mu r a m (lower n) (upper n) hmu hr ha.le
      (hlowerValid n) (hupperValid n)).2 hn
  simp only [lower, upper] at hsem ⊢
  rw [hsem]

/-- The two model-specific CTMC switching exponents throughout the bistable
rate interval.  The canonical lattice representatives differ from the paper's
floor representatives by at most one state, while retaining the saddle
summand explicitly. -/
theorem collective_bistable_switching_exponents_canonical
    (m : ℕ) (mu a r : ℝ) (hm : 3 ≤ m) (hmu : 0 < mu) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hrMinus : spinodalRateMinus m a < r)
    (hrPlus : r < spinodalRatePlus m a) :
    ∃ x₁ x₂ x₃,
      collectiveEquilibriumCurve m a x₁ = r ∧
      collectiveEquilibriumCurve m a x₂ = r ∧
      collectiveEquilibriumCurve m a x₃ = r ∧
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
      Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
        (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu
          (by
            have hrates := spinodalRates_eq_exp m a hm ha hdisc
            have hpositive : 0 < spinodalRateMinus m a := by
              rw [hrates.1]
              exact Real.exp_pos _
            exact hpositive.trans hrMinus)
          ha.le)
        (Renewal.StationaryLDP.latticeIndex n x₂ + 1)
        (latticeCeilIndex n x₁)) / (n + 1 : ℝ)) atTop
          (𝓝 (collectiveQuasipotential r a m x₂ -
            collectiveQuasipotential r a m x₁)) ∧
      Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
        (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu
          (by
            have hrates := spinodalRates_eq_exp m a hm ha hdisc
            have hpositive : 0 < spinodalRateMinus m a := by
              rw [hrates.1]
              exact Real.exp_pos _
            exact hpositive.trans hrMinus)
          ha.le)
        (latticeCeilIndex n x₂ - 1)
        (Renewal.StationaryLDP.latticeIndex n x₃)) / (n + 1 : ℝ)) atTop
          (𝓝 (collectiveQuasipotential r a m x₂ -
            collectiveQuasipotential r a m x₃)) := by
  have hrates := spinodalRates_eq_exp m a hm ha hdisc
  have hr : 0 < r := by
    have hpositive : 0 < spinodalRateMinus m a := by
      rw [hrates.1]
      exact Real.exp_pos _
    exact hpositive.trans hrMinus
  obtain ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hx₁0, hx₁₂, hx₂₃, hx₃1,
      hminLow, hmaxLow, hminHigh, hmaxHigh, _hbarrierLow, _hbarrierHigh⟩ :=
    collective_bistable_quasipotential_geometry m mu a r hm hmu ha hdisc
      hrMinus hrPlus
  have hup := collective_upward_meanHittingTime_exponent
    mu r a m x₁ x₂ hmu hr ha hx₁0.le hx₁₂ (hx₂₃.trans hx₃1) hminLow hmaxLow
  have hdown := collective_downward_meanHittingTime_exponent
    mu r a m x₂ x₃ hmu hr ha (hx₁0.trans hx₁₂) hx₂₃ hx₃1.le
      hminHigh hmaxHigh
  refine ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hx₁0, hx₁₂, hx₂₃, hx₃1, ?_, ?_⟩
  · simpa only using hup
  · simpa only using hdown

/-- The manuscript's collective switching theorem at its literal floor
indices.  In the whole bistable spinodal interval there are three ordered
equilibria, both quasipotential barriers are strictly positive, and the
normalized logarithms of the corresponding finite-CTMC mean hitting times
converge to those barriers. -/
theorem collective_switching_exponents
    (m : ℕ) (mu a r : ℝ) (hm : 3 ≤ m) (hmu : 0 < mu) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hrMinus : spinodalRateMinus m a < r)
    (hrPlus : r < spinodalRatePlus m a) :
    ∃ x₁ x₂ x₃,
      collectiveEquilibriumCurve m a x₁ = r ∧
      collectiveEquilibriumCurve m a x₂ = r ∧
      collectiveEquilibriumCurve m a x₃ = r ∧
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
      0 < collectiveQuasipotential r a m x₂ -
        collectiveQuasipotential r a m x₁ ∧
      0 < collectiveQuasipotential r a m x₂ -
        collectiveQuasipotential r a m x₃ ∧
      Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
        (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu
          (by
            have hrates := spinodalRates_eq_exp m a hm ha hdisc
            have hpositive : 0 < spinodalRateMinus m a := by
              rw [hrates.1]
              exact Real.exp_pos _
            exact hpositive.trans hrMinus)
          ha.le)
        (Renewal.StationaryLDP.latticeIndex n x₂)
        (Renewal.StationaryLDP.latticeIndex n x₁)) / (n + 1 : ℝ)) atTop
          (𝓝 (collectiveQuasipotential r a m x₂ -
            collectiveQuasipotential r a m x₁)) ∧
      Tendsto (fun n => Real.log (Renewal.FiniteCTMC.meanHittingTime
        (Renewal.FiniteCTMC.collectiveRates (n + 1) mu r a m hmu
          (by
            have hrates := spinodalRates_eq_exp m a hm ha hdisc
            have hpositive : 0 < spinodalRateMinus m a := by
              rw [hrates.1]
              exact Real.exp_pos _
            exact hpositive.trans hrMinus)
          ha.le)
        (Renewal.StationaryLDP.latticeIndex n x₂)
        (Renewal.StationaryLDP.latticeIndex n x₃)) / (n + 1 : ℝ)) atTop
          (𝓝 (collectiveQuasipotential r a m x₂ -
            collectiveQuasipotential r a m x₃)) := by
  have hrates := spinodalRates_eq_exp m a hm ha hdisc
  have hr : 0 < r := by
    have hpositive : 0 < spinodalRateMinus m a := by
      rw [hrates.1]
      exact Real.exp_pos _
    exact hpositive.trans hrMinus
  obtain ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hx₁0, hx₁₂, hx₂₃, hx₃1,
      hminLow, hmaxLow, hminHigh, hmaxHigh, hbarrierLow, hbarrierHigh⟩ :=
    collective_bistable_quasipotential_geometry m mu a r hm hmu ha hdisc
      hrMinus hrPlus
  have hup := collective_upwardFloor_meanHittingTime_exponent
    mu r a m x₁ x₂ hmu hr ha hx₁0.le hx₁₂ (hx₂₃.trans hx₃1)
      hminLow hmaxLow (sub_pos.mpr hbarrierLow)
  have hdown := collective_downwardFloor_meanHittingTime_exponent
    mu r a m x₂ x₃ hmu hr ha (hx₁0.trans hx₁₂) hx₂₃ hx₃1.le
      hminHigh hmaxHigh
  refine ⟨x₁, x₂, x₃, hroot₁, hroot₂, hroot₃, hx₁0, hx₁₂, hx₂₃, hx₃1,
    sub_pos.mpr hbarrierLow, sub_pos.mpr hbarrierHigh, ?_, ?_⟩
  · simpa only using hup
  · simpa only using hdown

/-- A maximum-term estimate for a positive finite sum, including the
subexponential cost of the number of summands. -/
theorem finite_sum_log_bounds
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (d I ε : ℝ)
    (hd : 0 < d)
    (hfpos : ∀ i ∈ s, 0 < f i)
    (hupper : ∀ i ∈ s, f i ≤ Real.exp (d * (I + ε)))
    (hwitness : ∃ i ∈ s, Real.exp (d * (I - ε)) ≤ f i)
    (hcard : (s.card : ℝ) ≤ Real.exp (d * ε)) :
    I - ε ≤ Real.log (∑ i ∈ s, f i) / d ∧
      Real.log (∑ i ∈ s, f i) / d ≤ I + 2 * ε := by
  obtain ⟨i, hi, hiLower⟩ := hwitness
  have hsumLower : Real.exp (d * (I - ε)) ≤ ∑ i ∈ s, f i := by
    exact hiLower.trans (Finset.single_le_sum (fun j hj => (hfpos j hj).le) hi)
  have hsumPos : 0 < ∑ i ∈ s, f i :=
    (Real.exp_pos _).trans_le hsumLower
  have hsumUpper : ∑ i ∈ s, f i ≤ Real.exp (d * (I + 2 * ε)) := by
    calc
      ∑ i ∈ s, f i ≤ ∑ _i ∈ s, Real.exp (d * (I + ε)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hupper j hj
      _ = (s.card : ℝ) * Real.exp (d * (I + ε)) := by simp
      _ ≤ Real.exp (d * ε) * Real.exp (d * (I + ε)) := by
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Real.exp (d * (I + 2 * ε)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  constructor
  · have hlog := Real.log_le_log (Real.exp_pos _) hsumLower
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hd).2 (by nlinarith)
  · have hlog := Real.log_le_log hsumPos hsumUpper
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ hd).2 (by nlinarith)

/-- If the finite maximum-term errors vanish, the normalized logarithms of
the corresponding finite sums converge to the barrier. -/
theorem finite_sum_switching_exponent
    (value error : ℕ → ℝ) (I : ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hbounds : ∀ n,
      I - error n ≤ value n ∧ value n ≤ I + 2 * error n) :
    Tendsto value atTop (𝓝 I) := by
  have hlower : Tendsto (fun n => I - error n) atTop (𝓝 (I - 0)) :=
    tendsto_const_nhds.sub herror
  have hupper : Tendsto (fun n => I + 2 * error n) atTop (𝓝 (I + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul herror)
  have hlower' : Tendsto (fun n => I - error n) atTop (𝓝 I) := by
    simpa using hlower
  have hupper' : Tendsto (fun n => I + 2 * error n) atTop (𝓝 I) := by
    simpa using hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower' hupper'
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

/-- Subexponential comparison transfers a hitting-time exponent to the
inverse switching probability. -/
theorem switching_probability_exponent_of_comparison
    (meanExit switchProbability comparisonError : ℕ → ℝ) (I : ℝ)
    (hMean : Tendsto (fun n => Real.log (meanExit n) / (n + 1 : ℝ))
      atTop (𝓝 I))
    (hCompare : ∀ n, 0 < switchProbability n ∧ 0 < meanExit n ∧
      -Real.log (switchProbability n) / (n + 1 : ℝ) =
        Real.log (meanExit n) / (n + 1 : ℝ) + comparisonError n)
    (hError : Tendsto comparisonError atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (switchProbability n) / (n + 1 : ℝ))
      atTop (𝓝 I) := by
  have heq : (fun n => -Real.log (switchProbability n) / (n + 1 : ℝ)) =
      fun n => Real.log (meanExit n) / (n + 1 : ℝ) + comparisonError n := by
    funext n
    exact (hCompare n).2.2
  rw [heq]
  simpa using hMean.add hError

/-- The two-sided consequence used in the collective switching theorem:
subexponential comparison with the two mean exit times transfers both CTMC
barriers to the corresponding switching probabilities. -/
theorem collective_switching_probability_exponents_of_comparison
    (meanMinus meanPlus pMinus pPlus errorMinus errorPlus : ℕ → ℝ)
    (Iminus Iplus : ℝ)
    (hMeanMinus : Tendsto
      (fun n => Real.log (meanMinus n) / (n + 1 : ℝ)) atTop (𝓝 Iminus))
    (hMeanPlus : Tendsto
      (fun n => Real.log (meanPlus n) / (n + 1 : ℝ)) atTop (𝓝 Iplus))
    (hCompareMinus : ∀ n, 0 < pMinus n ∧ 0 < meanMinus n ∧
      -Real.log (pMinus n) / (n + 1 : ℝ) =
        Real.log (meanMinus n) / (n + 1 : ℝ) + errorMinus n)
    (hComparePlus : ∀ n, 0 < pPlus n ∧ 0 < meanPlus n ∧
      -Real.log (pPlus n) / (n + 1 : ℝ) =
        Real.log (meanPlus n) / (n + 1 : ℝ) + errorPlus n)
    (hErrorMinus : Tendsto errorMinus atTop (𝓝 0))
    (hErrorPlus : Tendsto errorPlus atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (pMinus n) / (n + 1 : ℝ))
        atTop (𝓝 Iminus) ∧
      Tendsto (fun n => -Real.log (pPlus n) / (n + 1 : ℝ))
        atTop (𝓝 Iplus) := by
  exact ⟨switching_probability_exponent_of_comparison
      meanMinus pMinus errorMinus Iminus hMeanMinus hCompareMinus hErrorMinus,
    switching_probability_exponent_of_comparison
      meanPlus pPlus errorPlus Iplus hMeanPlus hComparePlus hErrorPlus⟩

/-- The exponential scale of a sum of two positive sequences is the smaller
of their negative logarithmic exponents.  This is the two-term
maximum-principle step used for the phase correlation length. -/
theorem negative_log_sum_exponent
    (p q : ℕ → ℝ) (Ip Iq : ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpLimit : Tendsto (fun n => -Real.log (p n) / (n + 1 : ℝ))
      atTop (𝓝 Ip))
    (hqLimit : Tendsto (fun n => -Real.log (q n) / (n + 1 : ℝ))
      atTop (𝓝 Iq)) :
    Tendsto (fun n => -Real.log (p n + q n) / (n + 1 : ℝ))
      atTop (𝓝 (min Ip Iq)) := by
  let a : ℕ → ℝ := fun n => -Real.log (p n) / (n + 1 : ℝ)
  let b : ℕ → ℝ := fun n => -Real.log (q n) / (n + 1 : ℝ)
  let correction : ℕ → ℝ := fun n => Real.log 2 / (n + 1 : ℝ)
  have hab : Tendsto (fun n => min (a n) (b n)) atTop (𝓝 (min Ip Iq)) :=
    hpLimit.min hqLimit
  have hcorr : Tendsto correction atTop (𝓝 0) := by
    simpa [correction, div_eq_mul_inv] using
      tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlower : Tendsto (fun n => min (a n) (b n) - correction n)
      atTop (𝓝 (min Ip Iq)) := by
    simpa using hab.sub hcorr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hab
  · intro n
    have hs : 0 < (n + 1 : ℝ) := by positivity
    have hmaxPos : 0 < max (p n) (q n) := lt_max_of_lt_left (hp n)
    have hsumPos : 0 < p n + q n := add_pos (hp n) (hq n)
    have hsumUpper : p n + q n ≤ 2 * max (p n) (q n) := by
      calc
        p n + q n ≤ max (p n) (q n) + max (p n) (q n) :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (p n) (q n) := by ring
    have hlogUpper := Real.log_le_log hsumPos hsumUpper
    rw [Real.log_mul (by norm_num) hmaxPos.ne'] at hlogUpper
    have hmaxLog :
        -Real.log (max (p n) (q n)) / (n + 1 : ℝ) = min (a n) (b n) := by
      change -Real.log (max (p n) (q n)) / (n + 1 : ℝ) =
        min (-Real.log (p n) / (n + 1 : ℝ))
          (-Real.log (q n) / (n + 1 : ℝ))
      rcases le_total (p n) (q n) with hpq | hqp
      · have hba : -Real.log (q n) / (n + 1 : ℝ) ≤
            -Real.log (p n) / (n + 1 : ℝ) := by
          exact (div_le_div_iff_of_pos_right hs).2
            (neg_le_neg (Real.log_le_log (hp n) hpq))
        simp only [max_eq_right hpq, min_eq_right hba]
      · have hab' : -Real.log (p n) / (n + 1 : ℝ) ≤
            -Real.log (q n) / (n + 1 : ℝ) := by
          exact (div_le_div_iff_of_pos_right hs).2
            (neg_le_neg (Real.log_le_log (hq n) hqp))
        simp only [max_eq_left hqp, min_eq_left hab']
    dsimp only [correction]
    rw [← hmaxLog]
    have hdiv := (div_le_div_iff_of_pos_right hs).2 hlogUpper
    rw [add_div] at hdiv
    convert neg_le_neg hdiv using 1 <;> ring
  · intro n
    have hs : 0 < (n + 1 : ℝ) := by positivity
    have hsumPos : 0 < p n + q n := add_pos (hp n) (hq n)
    have hpSum : p n ≤ p n + q n := le_add_of_nonneg_right (hq n).le
    have hqSum : q n ≤ p n + q n := le_add_of_nonneg_left (hp n).le
    have hpLog := Real.log_le_log (hp n) hpSum
    have hqLog := Real.log_le_log (hq n) hqSum
    dsimp only [a, b]
    apply le_min
    · exact (div_le_div_iff_of_pos_right hs).2 (neg_le_neg hpLog)
    · exact (div_le_div_iff_of_pos_right hs).2 (neg_le_neg hqLog)

/-- Reciprocal total switching probability, the asymptotic phase correlation
scale of the regenerative two-state reduction. -/
noncomputable def phaseCorrelationScale (pMinus pPlus : ℝ) : ℝ :=
  (pMinus + pPlus)⁻¹

/-- The stationary product of the two phase weights. -/
noncomputable def phaseMixtureAmplitude (pMinus pPlus : ℝ) : ℝ :=
  Renewal.twoPhaseMinusWeight pMinus pPlus *
    Renewal.twoPhasePlusWeight pMinus pPlus

/-- Large-deviation phase-memory law for the regenerative two-state
reduction.  The first conclusion gives the correlation-length exponent; the
second gives the exponential suppression of the stationary phase variance
away from coexistence. -/
theorem large_deviation_phase_memory_law
    (pMinus pPlus : ℕ → ℝ) (Iminus Iplus : ℝ)
    (hMinusPos : ∀ n, 0 < pMinus n) (hPlusPos : ∀ n, 0 < pPlus n)
    (hMinus : Tendsto
      (fun n => -Real.log (pMinus n) / (n + 1 : ℝ))
      atTop (𝓝 Iminus))
    (hPlus : Tendsto
      (fun n => -Real.log (pPlus n) / (n + 1 : ℝ))
      atTop (𝓝 Iplus)) :
    Tendsto
        (fun n => Real.log (phaseCorrelationScale (pMinus n) (pPlus n)) /
          (n + 1 : ℝ))
        atTop (𝓝 (min Iminus Iplus)) ∧
      Tendsto
        (fun n => Real.log (phaseMixtureAmplitude (pMinus n) (pPlus n)) /
          (n + 1 : ℝ))
        atTop (𝓝 (-|Iminus - Iplus|)) := by
  have hSum := negative_log_sum_exponent pMinus pPlus Iminus Iplus
    hMinusPos hPlusPos hMinus hPlus
  constructor
  · have heq : (fun n =>
        Real.log (phaseCorrelationScale (pMinus n) (pPlus n)) /
          (n + 1 : ℝ)) =
        fun n => -Real.log (pMinus n + pPlus n) / (n + 1 : ℝ) := by
      funext n
      rw [phaseCorrelationScale, Real.log_inv]
    rw [heq]
    exact hSum
  · have hMinusLog : Tendsto
        (fun n => Real.log (pMinus n) / (n + 1 : ℝ))
        atTop (𝓝 (-Iminus)) := by
      simpa only [neg_div, neg_neg] using hMinus.neg
    have hPlusLog : Tendsto
        (fun n => Real.log (pPlus n) / (n + 1 : ℝ))
        atTop (𝓝 (-Iplus)) := by
      simpa only [neg_div, neg_neg] using hPlus.neg
    have hSumLog : Tendsto
        (fun n => Real.log (pMinus n + pPlus n) / (n + 1 : ℝ))
        atTop (𝓝 (-min Iminus Iplus)) := by
      simpa only [neg_div, neg_neg] using hSum.neg
    have hCombined := (hMinusLog.add hPlusLog).sub
      (tendsto_const_nhds.mul hSumLog :
        Tendsto (fun n => 2 *
          (Real.log (pMinus n + pPlus n) / (n + 1 : ℝ)))
          atTop (𝓝 (2 * (-min Iminus Iplus))))
    have hPointwise : (fun n =>
        Real.log (phaseMixtureAmplitude (pMinus n) (pPlus n)) /
          (n + 1 : ℝ)) =
        fun n => Real.log (pMinus n) / (n + 1 : ℝ) +
          Real.log (pPlus n) / (n + 1 : ℝ) -
          2 * (Real.log (pMinus n + pPlus n) / (n + 1 : ℝ)) := by
      funext n
      have hm0 := (hMinusPos n).ne'
      have hp0 := (hPlusPos n).ne'
      have hs0 : pMinus n + pPlus n ≠ 0 :=
        (add_pos (hMinusPos n) (hPlusPos n)).ne'
      unfold phaseMixtureAmplitude Renewal.twoPhaseMinusWeight
        Renewal.twoPhasePlusWeight
      rw [Real.log_mul (div_ne_zero hp0 hs0) (div_ne_zero hm0 hs0),
        Real.log_div hp0 hs0, Real.log_div hm0 hs0]
      ring
    rw [hPointwise]
    convert hCombined using 1
    rcases le_total Iminus Iplus with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring

/-- At coexistence, convergence of the positive switching-probability ratio
gives a nondegenerate limiting phase-variance amplitude. -/
theorem maxwell_phase_amplitude_limit
    (pMinus pPlus : ℕ → ℝ) (mMinus mPlus c : ℝ)
    (hMinusPos : ∀ n, 0 < pMinus n) (hPlusPos : ∀ n, 0 < pPlus n)
    (hc : 0 < c) (hm : mMinus ≠ mPlus)
    (hRatio : Tendsto (fun n => pMinus n / pPlus n) atTop (𝓝 c)) :
    0 < c / (1 + c) ^ 2 * (mPlus - mMinus) ^ 2 ∧
      Tendsto
        (fun n => phaseMixtureAmplitude (pMinus n) (pPlus n) *
          (mPlus - mMinus) ^ 2)
        atTop (𝓝 (c / (1 + c) ^ 2 * (mPlus - mMinus) ^ 2)) := by
  have hcden : 1 + c ≠ 0 := (add_pos zero_lt_one hc).ne'
  have hcont : ContinuousAt (fun x : ℝ => x / (1 + x) ^ 2) c := by
    exact continuousAt_id.div
      ((continuousAt_const.add continuousAt_id).pow 2)
      (pow_ne_zero 2 hcden)
  have hAmpRatio : Tendsto
      (fun n => (pMinus n / pPlus n) /
        (1 + pMinus n / pPlus n) ^ 2)
      atTop (𝓝 (c / (1 + c) ^ 2)) := hcont.tendsto.comp hRatio
  have hPointwise : (fun n => phaseMixtureAmplitude (pMinus n) (pPlus n)) =
      fun n => (pMinus n / pPlus n) /
        (1 + pMinus n / pPlus n) ^ 2 := by
    funext n
    have hm0 := (hMinusPos n).ne'
    have hp0 := (hPlusPos n).ne'
    have hs0 : pMinus n + pPlus n ≠ 0 :=
      (add_pos (hMinusPos n) (hPlusPos n)).ne'
    unfold phaseMixtureAmplitude Renewal.twoPhaseMinusWeight
      Renewal.twoPhasePlusWeight
    rw [show 1 + pMinus n / pPlus n =
        (pMinus n + pPlus n) / pPlus n by
      field_simp [hp0]
      ring]
    field_simp [hp0, hs0]
  constructor
  · exact mul_pos (div_pos hc (sq_pos_of_ne_zero hcden))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.symm))
  · apply (hAmpRatio.mul_const ((mPlus - mMinus) ^ 2)).congr'
    filter_upwards with n
    rw [congrFun hPointwise n]

end Renewal.SwitchingExponent
