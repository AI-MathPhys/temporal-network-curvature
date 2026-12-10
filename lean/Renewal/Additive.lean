import Mathlib
import Mathlib.Topology.MetricSpace.Contracting

/-! # Additive-limit algebra
Closed-form additive limits, fixed-point identities, and quadratic floor optimization. -/

namespace Renewal

open MeasureTheory Set Filter

/-- Closed-form infinite-degree additive survival. -/
noncomputable def additiveLimitSurvival (m : ℕ) (ρ t Ψt : ℝ) : ℝ :=
  Ψt ^ ((1 : ℝ) / m) * Real.exp (-((1 - (1 : ℝ) / m) * ρ * t))

@[simp] theorem additiveLimitSurvival_one (ρ t Ψt : ℝ) :
    additiveLimitSurvival 1 ρ t Ψt = Ψt := by
  simp [additiveLimitSurvival]

/-- Abstract self-consistent selected-rate map. -/
noncomputable def additiveRateMap (integral : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 / integral r

/-- A fixed point of the selected-rate map is exactly the reciprocal integral equation. -/
theorem additive_rate_fixed_point_iff
    (integral : ℝ → ℝ) (r : ℝ) :
    additiveRateMap integral r = r ↔ 1 / integral r = r := by
  rfl

/-- Banach fixed-point form of additive rate self-consistency.  A globally
contracting selected-rate map has one reciprocal-integral solution, and every
fixed-point iteration converges to it. -/
theorem additive_selfconsistent_contraction
    (integral : ℝ → ℝ) (K : NNReal)
    (hcontract : ContractingWith K (additiveRateMap integral)) :
    let rStar := hcontract.fixedPoint (additiveRateMap integral)
    (1 / integral rStar = rStar) ∧
      (∀ r, 1 / integral r = r → r = rStar) ∧
      (∀ r₀, Tendsto (fun n => (additiveRateMap integral)^[n] r₀)
        atTop (nhds rStar)) := by
  dsimp only
  have hfixed := hcontract.fixedPoint_isFixedPt
  constructor
  · exact hfixed
  constructor
  · intro r hr
    exact hcontract.fixedPoint_unique hr
  · exact hcontract.tendsto_iterate_fixedPoint

/-- Closed-interval form of the manuscript's self-consistency proposition.
The derivative bound is given by an explicit constant `K < 1`, which is the
witness form of `sup r ∈ I, |Φ'(r)| < 1`. -/
theorem additive_selfconsistent_on_Icc
    (integral : ℝ → ℝ) (a b : ℝ) (K : NNReal) (hab : a ≤ b)
    (hmap : MapsTo (additiveRateMap integral) (Icc a b) (Icc a b))
    (hdiff : ∀ r ∈ Icc a b, DifferentiableAt ℝ (additiveRateMap integral) r)
    (hderiv : ∀ r ∈ Icc a b,
      ‖deriv (additiveRateMap integral) r‖₊ ≤ K)
    (hK : K < 1) :
    ∃ rStar ∈ Icc a b,
      1 / integral rStar = rStar ∧
      (∀ r ∈ Icc a b, 1 / integral r = r → r = rStar) ∧
      (∀ r₀ ∈ Icc a b,
        Tendsto (fun n => (additiveRateMap integral)^[n] r₀)
          atTop (nhds rStar)) := by
  let f := additiveRateMap integral
  have hcomplete : IsComplete (Icc a b) := isClosed_Icc.isComplete
  have hlip : LipschitzOnWith K f (Icc a b) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le hdiff hderiv (convex_Icc a b)
  have hcontract : ContractingWith K (hmap.restrict f (Icc a b) (Icc a b)) := by
    refine ⟨hK, ?_⟩
    intro x y
    exact hlip x.property y.property
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨rStar, hrStar, hfixed, _hconv, _hbound⟩ :=
    hcontract.exists_fixedPoint' hcomplete hmap ha (by
      rw [edist_dist]
      exact ENNReal.coe_ne_top)
  have hunique : ∀ r ∈ Icc a b, f r = r → r = rStar := by
    intro r hr hrfix
    by_contra hne
    have hdist : 0 < dist r rStar := dist_pos.mpr hne
    have hle := hlip hr hrStar
    dsimp [f] at hrfix hle
    rw [hrfix, hfixed] at hle
    simp only [edist_dist] at hle
    rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg] at hle
    norm_cast at hle
    have hleReal : dist r rStar ≤ (K : ℝ) * dist r rStar := by
      exact_mod_cast hle
    have hKreal : (K : ℝ) < 1 := by exact_mod_cast hK
    nlinarith
  refine ⟨rStar, hrStar, hfixed, hunique, ?_⟩
  intro r₀ hr₀
  obtain ⟨rLimit, hrLimit, hLimitFixed, hconv, _⟩ :=
    hcontract.exists_fixedPoint' hcomplete hmap hr₀ (by
      rw [edist_dist]
      exact ENNReal.coe_ne_top)
  rw [hunique rLimit hrLimit hLimitFixed] at hconv
  exact hconv

/-- Elementary short-time floor optimization. -/
theorem quadratic_floor
    (b K : ℝ) (hK : K ≠ 0) :
    b * (b / K) - (K / 2) * (b / K)^2 = b^2 / (2 * K) := by
  field_simp [hK]
  ring

/-- Positivity of the optimized floor for positive coefficients. -/
theorem quadratic_floor_pos
    (b K : ℝ) (hb : 0 < b) (hK : 0 < K) :
  0 < b^2 / (2 * K) := by positivity

/-- Second-order upper bound used in the additive short-time argument. -/
theorem exp_neg_le_one_sub_add_sq_half (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let p : ℝ := 1 + x + x ^ 2 / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hInv : (Real.exp x)⁻¹ ≤ p⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos x) hp).2 (by
      simpa [p] using Real.quadratic_le_exp_of_nonneg hx)
  rw [Real.exp_neg]
  refine hInv.trans ?_
  rw [show p⁻¹ = 1 / p by simp]
  apply (div_le_iff₀ hp).2
  dsimp [p]
  nlinarith [sq_nonneg (x ^ 2)]

/-- Supremum distance between two real-valued distribution functions. -/
noncomputable def cdfSupDistance (F G : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun t => |F t - G t|)

theorem abs_le_cdfSupDistance {F G : ℝ → ℝ}
    (hBound : ∀ t, |F t - G t| ≤ 1) (t : ℝ) :
    |F t - G t| ≤ cdfSupDistance F G := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    intro x hx
    rcases hx with ⟨s, rfl⟩
    exact hBound s
  · exact ⟨t, rfl⟩

/-- The additive CDF exceeds the target CDF by the claimed amount at any
short time satisfying the two explicit error-budget inequalities.  This is
the quantitative core of `thm:additive-floor`. -/
theorem additive_distortion_floor_at_time
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (H b0 K t : ℝ) (W : Ω → ℝ)
    (hW : 0 ≤ W) (hIntExp : Integrable (fun ω => Real.exp (-W ω)) μ)
    (hIntW : Integrable W μ) (hIntSq : Integrable (fun ω => (W ω) ^ 2) μ)
    (hMean : H / (m : ℝ) + b0 * t ≤ ∫ ω, W ω ∂μ)
    (hSecond : ∫ ω, (W ω) ^ 2 ∂μ ≤ K * t ^ 2)
    (hHazardBudget : (1 - 1 / (m : ℝ)) * H ≤ b0 * t / 4)
    (hMomentBudget : K * t ^ 2 / 2 ≤ b0 * t / 4) :
    b0 * t / 2 ≤
      (1 - ∫ ω, Real.exp (-W ω) ∂μ) - (1 - Real.exp (-H)) := by
  have hPolyInt : Integrable (fun ω => 1 - W ω + (W ω) ^ 2 / 2) μ :=
    (integrable_const 1).sub hIntW |>.add (hIntSq.div_const 2)
  have hExpMoment :
      ∫ ω, Real.exp (-W ω) ∂μ ≤
        ∫ ω, (1 - W ω + (W ω) ^ 2 / 2) ∂μ := by
    apply integral_mono_ae hIntExp hPolyInt
    exact Filter.Eventually.of_forall fun ω =>
      exp_neg_le_one_sub_add_sq_half (W ω) (hW ω)
  have hPolyEval :
      ∫ ω, (1 - W ω + (W ω) ^ 2 / 2) ∂μ =
        1 - ∫ ω, W ω ∂μ + (∫ ω, (W ω) ^ 2 ∂μ) / 2 := by
    calc
      (∫ ω, (1 - W ω + (W ω) ^ 2 / 2) ∂μ)
          = (∫ ω, 1 - W ω ∂μ) + (∫ ω, (W ω) ^ 2 / 2 ∂μ) :=
              integral_add ((integrable_const 1).sub hIntW) (hIntSq.div_const 2)
      _ = (1 - ∫ ω, W ω ∂μ) + (∫ ω, (W ω) ^ 2 ∂μ) / 2 := by
            rw [integral_sub (integrable_const 1) hIntW, integral_const, integral_div]
            simp
  have hAddCDF :
      H / (m : ℝ) + b0 * t - K * t ^ 2 / 2 ≤
        1 - ∫ ω, Real.exp (-W ω) ∂μ := by
    rw [hPolyEval] at hExpMoment
    linarith
  have hTargetCDF : 1 - Real.exp (-H) ≤ H := by
    linarith [Real.one_sub_le_exp_neg H]
  have hSplit : H = H / (m : ℝ) + (1 - 1 / (m : ℝ)) * H := by ring
  linarith

/-- Kolmogorov-distance form of the explicit additive distortion floor. -/
theorem additive_distortion_floor
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (H b0 K t : ℝ) (W : Ω → ℝ)
    (Fadd Ftarget : ℝ → ℝ)
    (hW : 0 ≤ W) (hIntExp : Integrable (fun ω => Real.exp (-W ω)) μ)
    (hIntW : Integrable W μ) (hIntSq : Integrable (fun ω => (W ω) ^ 2) μ)
    (hMean : H / (m : ℝ) + b0 * t ≤ ∫ ω, W ω ∂μ)
    (hSecond : ∫ ω, (W ω) ^ 2 ∂μ ≤ K * t ^ 2)
    (hHazardBudget : (1 - 1 / (m : ℝ)) * H ≤ b0 * t / 4)
    (hMomentBudget : K * t ^ 2 / 2 ≤ b0 * t / 4)
    (hFadd : Fadd t = 1 - ∫ ω, Real.exp (-W ω) ∂μ)
    (hFtarget : Ftarget t = 1 - Real.exp (-H))
    (hCDFBound : ∀ s, |Fadd s - Ftarget s| ≤ 1) :
    b0 * t / 2 ≤ cdfSupDistance Fadd Ftarget := by
  have hAt := additive_distortion_floor_at_time μ m H b0 K t W hW hIntExp hIntW hIntSq
    hMean hSecond hHazardBudget hMomentBudget
  have hSigned : b0 * t / 2 ≤ Fadd t - Ftarget t := by
    rw [hFadd, hFtarget]
    exact hAt
  exact hSigned.trans (le_abs_self _ |>.trans (abs_le_cdfSupDistance hCDFBound t))

/-- The explicit short-time witness from equation `eq:tstar`, in the
interaction case `m ≥ 2`. -/
noncomputable def additiveTStar
    (m : ℕ) (L δ tr b0 K : ℝ) : ℝ :=
  min tr <| min
    ((b0 / (4 * (1 - 1 / (m : ℝ)) * L)) ^ (1 / δ : ℝ))
    (b0 / (2 * K))

theorem additiveTStar_pos_le_tr
    (m : ℕ) (L δ tr b0 K : ℝ)
    (hm : 2 ≤ m) (hL : 0 < L) (htr : 0 < tr)
    (hb0 : 0 < b0) (hK : 0 < K) :
    0 < additiveTStar m L δ tr b0 K ∧ additiveTStar m L δ tr b0 K ≤ tr := by
  have hmReal : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hm)
  have hm0 : (0 : ℝ) < m := lt_trans zero_lt_one hmReal
  have hc : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm0]
    exact hmReal
  have hA : 0 < b0 / (4 * (1 - 1 / (m : ℝ)) * L) := by positivity
  have hAPow :
      0 < (b0 / (4 * (1 - 1 / (m : ℝ)) * L)) ^ (1 / δ : ℝ) :=
    Real.rpow_pos_of_pos hA _
  have hB : 0 < b0 / (2 * K) := by positivity
  constructor
  · simp only [additiveTStar]
    exact lt_min htr (lt_min hAPow hB)
  · exact min_le_left _ _

theorem additiveTStar_pos_and_budgets
    (m : ℕ) (L δ tr b0 K H : ℝ)
    (hm : 2 ≤ m) (hL : 0 < L) (hδ : 0 < δ) (htr : 0 < tr)
    (hb0 : 0 < b0) (hK : 0 < K)
    (hH : H ≤ L * additiveTStar m L δ tr b0 K ^ (1 + δ)) :
    0 < additiveTStar m L δ tr b0 K ∧
      additiveTStar m L δ tr b0 K ≤ tr ∧
      (1 - 1 / (m : ℝ)) * H ≤ b0 * additiveTStar m L δ tr b0 K / 4 ∧
      K * additiveTStar m L δ tr b0 K ^ 2 / 2 ≤
        b0 * additiveTStar m L δ tr b0 K / 4 := by
  let c : ℝ := 1 - 1 / (m : ℝ)
  have hmReal : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hm)
  have hc : 0 < c := by
    dsimp [c]
    have hm0 : (0 : ℝ) < m := lt_trans zero_lt_one hmReal
    rw [sub_pos, div_lt_one hm0]
    exact hmReal
  let A : ℝ := b0 / (4 * c * L)
  have hden : 0 < 4 * c * L := by positivity
  have hA : 0 < A := div_pos hb0 hden
  let B : ℝ := b0 / (2 * K)
  have hB : 0 < B := by dsimp [B]; positivity
  have hDef : additiveTStar m L δ tr b0 K = min tr (min (A ^ (1 / δ : ℝ)) B) := by
    simp [additiveTStar, A, B, c]
  have hAPow : 0 < A ^ (1 / δ : ℝ) := Real.rpow_pos_of_pos hA _
  have htPos : 0 < additiveTStar m L δ tr b0 K := by
    rw [hDef]
    exact lt_min htr (lt_min hAPow hB)
  have htLeTr : additiveTStar m L δ tr b0 K ≤ tr := by
    rw [hDef]
    exact min_le_left _ _
  have htLeA : additiveTStar m L δ tr b0 K ≤ A ^ (1 / δ : ℝ) := by
    rw [hDef]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have htLeB : additiveTStar m L δ tr b0 K ≤ B := by
    rw [hDef]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have htDelta : additiveTStar m L δ tr b0 K ^ δ ≤ A := by
    calc
      additiveTStar m L δ tr b0 K ^ δ
          ≤ (A ^ (1 / δ : ℝ)) ^ δ :=
            Real.rpow_le_rpow htPos.le htLeA hδ.le
      _ = A := by
        rw [← Real.rpow_mul hA.le]
        have : (1 / δ : ℝ) * δ = 1 := by field_simp
        rw [this, Real.rpow_one]
  have hHazardBudget : c * H ≤ b0 * additiveTStar m L δ tr b0 K / 4 := by
    calc
      c * H ≤ c * (L * additiveTStar m L δ tr b0 K ^ (1 + δ)) :=
        mul_le_mul_of_nonneg_left hH hc.le
      _ = (c * L * additiveTStar m L δ tr b0 K) *
          additiveTStar m L δ tr b0 K ^ δ := by
            rw [Real.rpow_add htPos, Real.rpow_one]
            ring
      _ ≤ (c * L * additiveTStar m L δ tr b0 K) * A :=
        mul_le_mul_of_nonneg_left htDelta (by positivity)
      _ = b0 * additiveTStar m L δ tr b0 K / 4 := by
        dsimp [A]
        field_simp [ne_of_gt hc, ne_of_gt hL]
  have hMomentScale :
      K * additiveTStar m L δ tr b0 K ≤ b0 / 2 := by
    calc
      K * additiveTStar m L δ tr b0 K ≤ K * B :=
        mul_le_mul_of_nonneg_left htLeB hK.le
      _ = b0 / 2 := by
        dsimp [B]
        field_simp [ne_of_gt hK]
  have hMomentBudget :
      K * additiveTStar m L δ tr b0 K ^ 2 / 2 ≤
        b0 * additiveTStar m L δ tr b0 K / 4 := by
    have := mul_le_mul_of_nonneg_right hMomentScale htPos.le
    nlinarith
  exact ⟨htPos, htLeTr, by simpa [c] using hHazardBudget, hMomentBudget⟩

/-- Fully explicit form of the manuscript's additive distortion floor for
group interactions (`m ≥ 2`). -/
theorem explicit_additive_distortion_floor
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (L δ tr b0 K H : ℝ) (W : Ω → ℝ)
    (Fadd Ftarget : ℝ → ℝ)
    (hm : 2 ≤ m) (hL : 0 < L) (hδ : 0 < δ) (htr : 0 < tr)
    (hb0 : 0 < b0) (hK : 0 < K)
    (hH : H ≤ L * additiveTStar m L δ tr b0 K ^ (1 + δ))
    (hW : 0 ≤ W) (hIntExp : Integrable (fun ω => Real.exp (-W ω)) μ)
    (hIntW : Integrable W μ) (hIntSq : Integrable (fun ω => (W ω) ^ 2) μ)
    (hMean : H / (m : ℝ) + b0 * additiveTStar m L δ tr b0 K ≤ ∫ ω, W ω ∂μ)
    (hSecond : ∫ ω, (W ω) ^ 2 ∂μ ≤
      K * additiveTStar m L δ tr b0 K ^ 2)
    (hFadd : Fadd (additiveTStar m L δ tr b0 K) =
      1 - ∫ ω, Real.exp (-W ω) ∂μ)
    (hFtarget : Ftarget (additiveTStar m L δ tr b0 K) = 1 - Real.exp (-H))
    (hCDFBound : ∀ s, |Fadd s - Ftarget s| ≤ 1) :
    b0 * additiveTStar m L δ tr b0 K / 2 ≤ cdfSupDistance Fadd Ftarget ∧
      0 < b0 * additiveTStar m L δ tr b0 K / 2 := by
  obtain ⟨htPos, _htLeTr, hHazardBudget, hMomentBudget⟩ :=
    additiveTStar_pos_and_budgets m L δ tr b0 K H hm hL hδ htr hb0 hK hH
  constructor
  · exact additive_distortion_floor μ m H b0 K (additiveTStar m L δ tr b0 K) W
      Fadd Ftarget hW hIntExp hIntW hIntSq hMean hSecond hHazardBudget
      hMomentBudget hFadd hFtarget hCDFBound
  · positivity

/-- Manuscript form of the distortion floor, deriving the evaluated hazard
bound at `tStar` from the refractory estimate on `[0, tr]`. -/
theorem explicit_additive_distortion_floor_from_refractory
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (L δ tr b0 K : ℝ) (cumulativeHazard : ℝ → ℝ) (W : Ω → ℝ)
    (Fadd Ftarget : ℝ → ℝ)
    (hm : 2 ≤ m) (hL : 0 < L) (hδ : 0 < δ) (htr : 0 < tr)
    (hb0 : 0 < b0) (hK : 0 < K)
    (hRefractory : ∀ t ∈ Set.Icc 0 tr,
      cumulativeHazard t ≤ L * t ^ (1 + δ))
    (hW : 0 ≤ W) (hIntExp : Integrable (fun ω => Real.exp (-W ω)) μ)
    (hIntW : Integrable W μ) (hIntSq : Integrable (fun ω => (W ω) ^ 2) μ)
    (hMean : cumulativeHazard (additiveTStar m L δ tr b0 K) / (m : ℝ) +
      b0 * additiveTStar m L δ tr b0 K ≤ ∫ ω, W ω ∂μ)
    (hSecond : ∫ ω, (W ω) ^ 2 ∂μ ≤
      K * additiveTStar m L δ tr b0 K ^ 2)
    (hFadd : Fadd (additiveTStar m L δ tr b0 K) =
      1 - ∫ ω, Real.exp (-W ω) ∂μ)
    (hFtarget : Ftarget (additiveTStar m L δ tr b0 K) =
      1 - Real.exp (-cumulativeHazard (additiveTStar m L δ tr b0 K)))
    (hCDFBound : ∀ s, |Fadd s - Ftarget s| ≤ 1) :
    b0 * additiveTStar m L δ tr b0 K / 2 ≤ cdfSupDistance Fadd Ftarget ∧
      0 < b0 * additiveTStar m L δ tr b0 K / 2 := by
  have htPos : 0 < additiveTStar m L δ tr b0 K := by
    exact (additiveTStar_pos_le_tr m L δ tr b0 K hm hL htr hb0 hK).1
  have htLe : additiveTStar m L δ tr b0 K ≤ tr := by
    exact (additiveTStar_pos_le_tr m L δ tr b0 K hm hL htr hb0 hK).2
  have hHazard := hRefractory _ ⟨htPos.le, htLe⟩
  exact explicit_additive_distortion_floor μ m L δ tr b0 K
    (cumulativeHazard (additiveTStar m L δ tr b0 K)) W Fadd Ftarget
    hm hL hδ htr hb0 hK hHazard hW hIntExp hIntW hIntSq hMean hSecond
    hFadd hFtarget hCDFBound

/-- The map `x ↦ exp (-x)` is one-Lipschitz on the nonnegative half-line. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hExp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hOne : Real.exp (-x) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hGapNonneg : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have : Real.exp (-(y - x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hGapLe : 1 - Real.exp (-(y - x)) ≤ y - x := by
    linarith [Real.one_sub_le_exp_neg (y - x)]
  have hFactor :
      Real.exp (-x) - Real.exp (-y) =
        Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [show Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) by
      rw [← Real.exp_add]
      congr 1
      ring]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hExp), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    hFactor]
  calc
    Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ 1 * (1 - Real.exp (-(y - x))) :=
          mul_le_mul_of_nonneg_right hOne hGapNonneg
    _ ≤ y - x := by simpa using hGapLe

/-- Quantitative expectation bound behind the functional additive limit. -/
theorem expected_exp_neg_error_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V E : Ω → ℝ) (c : ℝ)
    (hV : 0 ≤ V) (hc : 0 ≤ c)
    (hIntExp : Integrable (fun ω => Real.exp (-V ω)) μ)
    (hIntE : Integrable E μ)
    (hMajor : ∀ ω, |V ω - c| ≤ E ω) :
    |(∫ ω, Real.exp (-V ω) ∂μ) - Real.exp (-c)| ≤ ∫ ω, E ω ∂μ := by
  have hConst : ∫ _ : Ω, Real.exp (-c) ∂μ = Real.exp (-c) := by simp
  rw [← hConst, ← integral_sub hIntExp (integrable_const _)]
  have hNorm := norm_integral_le_of_norm_le
    (f := fun ω => Real.exp (-V ω) - Real.exp (-c)) hIntE <|
      Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using
          (abs_exp_neg_sub_exp_neg_le (hV ω) hc).trans (hMajor ω)
  simpa [Real.norm_eq_abs] using hNorm

/-- Compact-uniform form of the functional infinite-degree additive limit.
The function `E n T` is a measurable majorant for the path supremum appearing
in equation `eq:functional-LLN`; using a majorant makes the measurability
requirement explicit. -/
theorem functional_additive_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : ℕ → ℝ → Ω → ℝ) (E : ℕ → ℝ → Ω → ℝ)
    (rootSurvival limitClock : ℝ → ℝ) (T : ℝ)
    (hRoot : ∀ t ∈ Set.Icc 0 T, 0 ≤ rootSurvival t ∧ rootSurvival t ≤ 1)
    (hClock : ∀ t ∈ Set.Icc 0 T, 0 ≤ limitClock t)
    (hV : ∀ n t, 0 ≤ V n t)
    (hIntExp : ∀ n t, Integrable (fun ω => Real.exp (-V n t ω)) μ)
    (hIntE : ∀ n, Integrable (E n T) μ)
    (hMajor : ∀ n t, t ∈ Set.Icc 0 T → ∀ ω,
      |V n t ω - limitClock t| ≤ E n T ω)
    (hLLN : Tendsto (fun n => ∫ ω, E n T ω ∂μ) atTop (nhds 0)) :
    TendstoUniformlyOn
      (fun n t => rootSurvival t * ∫ ω, Real.exp (-V n t ω) ∂μ)
      (fun t => rootSurvival t * Real.exp (-limitClock t))
      atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hEventually : ∀ᶠ n in atTop, ∫ ω, E n T ω ∂μ < ε :=
    (tendsto_order.1 hLLN).2 ε hε
  filter_upwards [hEventually] with n hn
  intro t ht
  have hExpectation := expected_exp_neg_error_le μ (V n t) (E n T) (limitClock t)
    (hV n t) (hClock t ht) (hIntExp n t) (hIntE n) (hMajor n t ht)
  rw [Real.dist_eq, ← mul_sub, abs_mul,
    abs_sub_comm (Real.exp (-limitClock t))]
  calc
    |rootSurvival t| *
        |(∫ ω, Real.exp (-V n t ω) ∂μ) - Real.exp (-limitClock t)|
        ≤ 1 * (∫ ω, E n T ω ∂μ) := by
          apply mul_le_mul (by simpa [abs_of_nonneg (hRoot t ht).1] using (hRoot t ht).2)
            hExpectation (abs_nonneg _) zero_le_one
    _ < ε := by simpa using hn

/-- Exact specialization to the limiting survival law displayed in
`thm:additive-limit`. -/
theorem functional_infinite_degree_additive_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (rStar T : ℝ) (targetSurvival : ℝ → ℝ)
    (V : ℕ → ℝ → Ω → ℝ) (E : ℕ → ℝ → Ω → ℝ)
    (hm : 1 ≤ m) (hr : 0 ≤ rStar)
    (hRoot : ∀ t ∈ Set.Icc 0 T,
      0 ≤ targetSurvival t ^ (1 / (m : ℝ)) ∧
        targetSurvival t ^ (1 / (m : ℝ)) ≤ 1)
    (hV : ∀ n t, 0 ≤ V n t)
    (hIntExp : ∀ n t, Integrable (fun ω => Real.exp (-V n t ω)) μ)
    (hIntE : ∀ n, Integrable (E n T) μ)
    (hMajor : ∀ n t, t ∈ Set.Icc 0 T → ∀ ω,
      |V n t ω - (1 - 1 / (m : ℝ)) * rStar * t| ≤ E n T ω)
    (hLLN : Tendsto (fun n => ∫ ω, E n T ω ∂μ) atTop (nhds 0)) :
    TendstoUniformlyOn
      (fun n t => targetSurvival t ^ (1 / (m : ℝ)) *
        ∫ ω, Real.exp (-V n t ω) ∂μ)
      (fun t => additiveLimitSurvival m rStar t (targetSurvival t))
      atTop (Set.Icc 0 T) := by
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hClock : ∀ t ∈ Set.Icc 0 T,
      0 ≤ (1 - 1 / (m : ℝ)) * rStar * t := by
    intro t ht
    have hmPos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmReal
    have hc : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hmPos]
      exact hmReal
    exact mul_nonneg (mul_nonneg hc hr) ht.1
  simpa [additiveLimitSurvival, mul_assoc] using
    functional_additive_limit μ V E
      (fun t => targetSurvival t ^ (1 / (m : ℝ)))
      (fun t => (1 - 1 / (m : ℝ)) * rStar * t) T
      hRoot hClock hV hIntExp hIntE hMajor hLLN

end Renewal
