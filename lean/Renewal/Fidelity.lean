import Renewal.Cavity
import Renewal.CavityMean
import Renewal.Concentration
import Renewal.EffectiveDegree
import Mathlib.Analysis.Convex.Integral

/-! # Uniform survival fidelity

Bulk--tail estimates converting the exact cavity Feynman--Kac formula and a
pathwise sub-Gaussian estimate into a uniform `O(d_eff^-1)` survival bound.
-/

namespace Renewal

open MeasureTheory ProbabilityTheory Set

/-- Bulk cutoff used in the manuscript proof. -/
noncomputable def fidelityEta (M : Real) : Real :=
  min 1 (1 / (16 * M ^ 2))

/-- An explicit degree threshold; the manuscript only asserts existence. -/
noncomputable def fidelityThreshold (A : Real) : Real :=
  max 1 (4 * A)

/-- An explicit uniform-fidelity constant. -/
noncomputable def fidelityConstant (A M : Real) : Real :=
  2 * A + 160 * M ^ 2 + 3 / fidelityEta M

theorem fidelityEta_pos (M : Real) (hM : 0 < M) :
    0 < fidelityEta M := by
  unfold fidelityEta
  positivity

theorem two_mul_sq_mul_fidelityEta_le (M : Real) (hM : 0 < M) :
    2 * M ^ 2 * fidelityEta M <= 1 / 8 := by
  have hEta : fidelityEta M <= 1 / (16 * M ^ 2) := by
    exact min_le_right _ _
  calc
    2 * M ^ 2 * fidelityEta M <=
        2 * M ^ 2 * (1 / (16 * M ^ 2)) := by
      gcongr
    _ = 1 / 8 := by
      field_simp [ne_of_gt hM]
      ring

theorem fidelityThreshold_pos (A : Real) : 0 < fidelityThreshold A := by
  unfold fidelityThreshold
  positivity

theorem degree_ge_four_mul_of_ge_threshold (A D : Real)
    (hD : fidelityThreshold A <= D) : 4 * A <= D := by
  exact (le_max_right 1 (4 * A)).trans hD

/-- Elementary bound used to make the bulk estimate uniform in cumulative
hazard. -/
theorem mul_exp_neg_half_le_two (x : Real) :
    x * Real.exp (-x / 2) <= 2 := by
  have hxexp : x <= 2 * Real.exp (x / 2) := by
    have h := Real.add_one_le_exp (x / 2)
    nlinarith
  calc
    x * Real.exp (-x / 2) <=
        (2 * Real.exp (x / 2)) * Real.exp (-x / 2) := by
      gcongr
    _ = 2 := by
      rw [mul_assoc, <- Real.exp_add]
      ring_nf
      simp

/-- Quadratic companion to `mul_exp_neg_half_le_two`. -/
theorem sq_mul_exp_neg_half_le_sixteen (x : Real) (hx : 0 <= x) :
    x ^ 2 * Real.exp (-x / 2) <= 16 := by
  have hxexp : x <= 4 * Real.exp (x / 4) := by
    have h := Real.add_one_le_exp (x / 4)
    nlinarith
  have hsq : x ^ 2 <= 16 * Real.exp (x / 2) := by
    have := sq_le_sq' (by nlinarith) hxexp
    rw [mul_pow, <- Real.exp_nat_mul] at this
    norm_num at this ⊢
    convert this using 1
    ring_nf
  calc
    x ^ 2 * Real.exp (-x / 2) <=
        (16 * Real.exp (x / 2)) * Real.exp (-x / 2) := by
      gcongr
    _ = 16 := by
      rw [mul_assoc, <- Real.exp_add]
      ring_nf
      simp

/-- Exponential decay is bounded by its reciprocal envelope. -/
theorem exp_neg_le_inv (x : Real) (hx : 0 < x) :
    Real.exp (-x) <= 1 / x := by
  rw [Real.exp_neg, div_eq_mul_inv, one_mul]
  apply (inv_le_inv₀ (Real.exp_pos x) hx).2
  linarith [Real.add_one_le_exp x]

/-- The bulk part of the fidelity proof.  `ratio` is the exponential cavity
correction `E exp(-Y)` and `B` is its sub-Gaussian exponent envelope. -/
theorem bulk_fidelity_bound
    (A M D H ratio effective target : Real)
    (hA : 0 <= A) (hM : 0 < M)
    (hD : fidelityThreshold A <= D) (hH : 0 <= H)
    (hBulk : H <= fidelityEta M * D)
    (hEffective : effective = Real.exp (-H) * ratio)
    (hTarget : target = Real.exp (-H))
    (hRatioLower :
      Real.exp (-(A * H / D + 2 * M ^ 2 * H ^ 2 / D)) <= ratio)
    (hRatioUpper :
      ratio <= Real.exp (A * H / D + 2 * M ^ 2 * H ^ 2 / D)) :
    |effective - target| <= (2 * A + 32 * M ^ 2) / D := by
  let B := A * H / D + 2 * M ^ 2 * H ^ 2 / D
  have hDpos : 0 < D := (fidelityThreshold_pos A).trans_le hD
  have hD4 : 4 * A <= D := degree_ge_four_mul_of_ge_threshold A D hD
  have hAD : A / D <= 1 / 4 := by
    apply (div_le_iff₀ hDpos).2
    nlinarith
  have hEta := two_mul_sq_mul_fidelityEta_le M hM
  have hMH : 2 * M ^ 2 * H / D <= 1 / 8 := by
    have hMD : 0 < fidelityEta M * D :=
      mul_pos (fidelityEta_pos M hM) hDpos
    have hscale : 2 * M ^ 2 * H <= (1 / 8) * D := by
      calc
        2 * M ^ 2 * H <= 2 * M ^ 2 * (fidelityEta M * D) := by
          gcongr
        _ <= (1 / 8) * D := by
          nlinarith
    exact (div_le_iff₀ hDpos).2 (by nlinarith)
  have hBnonneg : 0 <= B := by
    dsimp [B]
    positivity
  have hBle : B <= H / 2 := by
    dsimp [B]
    have h1 : A * H / D <= H / 4 := by
      calc
        A * H / D = (A / D) * H := by ring
        _ <= (1 / 4) * H := by gcongr
        _ = H / 4 := by ring
    have h2 : 2 * M ^ 2 * H ^ 2 / D <= H / 8 := by
      calc
        2 * M ^ 2 * H ^ 2 / D =
            (2 * M ^ 2 * H / D) * H := by ring
        _ <= (1 / 8) * H := by gcongr
        _ = H / 8 := by ring
    linarith
  have hRatioAbs : |ratio - 1| <= Real.exp B - 1 := by
    rw [abs_le]
    constructor
    · have hlinear : 1 - B <= ratio := by
        exact (Real.one_sub_le_exp_neg B).trans hRatioLower
      have hexp := Real.add_one_le_exp B
      nlinarith
    · exact sub_le_sub_right hRatioUpper 1
  have hExpSub : Real.exp B - 1 <= B * Real.exp B := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg B)
      (Real.exp_nonneg B)
    rw [mul_sub, mul_one, <- Real.exp_add] at h
    norm_num at h
    nlinarith
  have hPoly :
      (A * H + 2 * M ^ 2 * H ^ 2) * Real.exp (-H / 2) <=
        2 * A + 32 * M ^ 2 := by
    have h1 := mul_exp_neg_half_le_two H
    have h2 := sq_mul_exp_neg_half_le_sixteen H hH
    nlinarith [mul_nonneg hA (sub_nonneg.mpr h1),
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr h2)]
  rw [hEffective, hTarget]
  have hfactor : Real.exp (-H) * ratio - Real.exp (-H) =
      Real.exp (-H) * (ratio - 1) := by ring
  rw [hfactor]
  rw [abs_mul, abs_of_pos (Real.exp_pos (-H))]
  calc
    Real.exp (-H) * |ratio - 1| <=
        Real.exp (-H) * (Real.exp B - 1) := by gcongr
    _ <= Real.exp (-H) * (B * Real.exp B) := by gcongr
    _ = B * (Real.exp (-H) * Real.exp B) := by ring
    _ = B * Real.exp (-H + B) := by
      exact congrArg (fun z : Real => B * z) (Real.exp_add (-H) B).symm
    _ <= B * Real.exp (-H / 2) := by
      gcongr
      linarith
    _ = ((A * H + 2 * M ^ 2 * H ^ 2) * Real.exp (-H / 2)) / D := by
      dsimp [B]
      field_simp
    _ <= (2 * A + 32 * M ^ 2) / D := by
      exact div_le_div_of_nonneg_right hPoly hDpos.le

/-- The large-cumulative-hazard part of the fidelity proof.  The first term in
`hEffectiveTail` is the contribution from paths with killing intensity above
`H/2`; the second is the sub-Gaussian lower-tail probability. -/
theorem tail_fidelity_bound
    (A M D H effective target : Real)
    (hM : 0 < M) (hD : fidelityThreshold A <= D)
    (hTailRegion : fidelityEta M * D < H)
    (hEffectiveNonneg : 0 <= effective)
    (hTarget : target = Real.exp (-H))
    (hEffectiveTail : effective <=
      Real.exp (-H / 2) + Real.exp (-D / (128 * M ^ 2))) :
    |effective - target| <= (3 / fidelityEta M + 128 * M ^ 2) / D := by
  have hDpos : 0 < D := (fidelityThreshold_pos A).trans_le hD
  have hEtaPos := fidelityEta_pos M hM
  have hEtaDPos : 0 < fidelityEta M * D := mul_pos hEtaPos hDpos
  have hHpos : 0 < H := hEtaDPos.trans hTailRegion
  have hHalfPos : 0 < H / 2 := by positivity
  have hHalfDecay : Real.exp (-H / 2) <= (2 / fidelityEta M) / D := by
    calc
      Real.exp (-H / 2) <= 1 / (H / 2) := by
        simpa [neg_div] using exp_neg_le_inv (H / 2) hHalfPos
      _ = 2 / H := by field_simp
      _ <= 2 / (fidelityEta M * D) := by
        exact (div_le_div_iff₀ hHpos hEtaDPos).2 (by nlinarith)
      _ = (2 / fidelityEta M) / D := by field_simp
  have hTargetDecay : Real.exp (-H) <= (1 / fidelityEta M) / D := by
    calc
      Real.exp (-H) <= 1 / H := exp_neg_le_inv H hHpos
      _ <= 1 / (fidelityEta M * D) := by
        exact (div_le_div_iff₀ hHpos hEtaDPos).2 (by nlinarith)
      _ = (1 / fidelityEta M) / D := by field_simp
  have hScalePos : 0 < D / (128 * M ^ 2) := by positivity
  have hProbabilityDecay :
      Real.exp (-D / (128 * M ^ 2)) <= (128 * M ^ 2) / D := by
    calc
      Real.exp (-D / (128 * M ^ 2)) <=
          1 / (D / (128 * M ^ 2)) :=
        by simpa [neg_div] using
          exp_neg_le_inv (D / (128 * M ^ 2)) hScalePos
      _ = (128 * M ^ 2) / D := by field_simp
  rw [hTarget]
  calc
    |effective - Real.exp (-H)| <= effective + Real.exp (-H) := by
      simpa [abs_of_nonneg hEffectiveNonneg, abs_of_pos (Real.exp_pos (-H))] using
        abs_sub_le effective 0 (Real.exp (-H))
    _ <= Real.exp (-H / 2) + Real.exp (-D / (128 * M ^ 2)) +
        Real.exp (-H) := by linarith
    _ <= (2 / fidelityEta M) / D + (128 * M ^ 2) / D +
        (1 / fidelityEta M) / D := by gcongr
    _ = (3 / fidelityEta M + 128 * M ^ 2) / D := by ring

/-- The exponential-moment sandwich used in the bulk region, derived directly
from a centered sub-Gaussian cavity fluctuation. -/
theorem cavity_ratio_bounds_of_subgaussian
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (A M D H mean : Real) (Y : Omega -> Real)
    (hD : 0 < D)
    (hMean : |mean| <= (A / D) * H)
    (hCentered : integral (μ := mu) (fun omega => Y omega - mean) = 0)
    (hSubgaussian : HasSubgaussianMGF (fun omega => Y omega - mean)
      ⟨4 * M ^ 2 * H ^ 2 / D, by positivity⟩ mu) :
    Real.exp (-(A * H / D + 2 * M ^ 2 * H ^ 2 / D)) <=
        integral (μ := mu) (fun omega => Real.exp (-Y omega)) /\
      integral (μ := mu) (fun omega => Real.exp (-Y omega)) <=
        Real.exp (A * H / D + 2 * M ^ 2 * H ^ 2 / D) := by
  let X : Omega -> Real := fun omega => Y omega - mean
  have hRatioEq : integral (μ := mu) (fun omega => Real.exp (-Y omega)) =
      Real.exp (-mean) * mgf X mu (-1) := by
    rw [mgf, <- integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with omega
    dsimp [X]
    rw [show -Y omega = -mean + (-1) * (Y omega - mean) by ring,
      Real.exp_add]
  have hMgfUpper := hSubgaussian.mgf_le (-1)
  have hMgfUpper' : mgf X mu (-1) <=
      Real.exp (2 * M ^ 2 * H ^ 2 / D) := by
    calc
      mgf X mu (-1) <= Real.exp ((4 * M ^ 2 * H ^ 2 / D) / 2) := by
        simpa [X] using hMgfUpper
      _ = Real.exp (2 * M ^ 2 * H ^ 2 / D) := by
        apply congrArg Real.exp
        ring
  have hXIntegrable : Integrable X mu := by
    simpa [X] using hSubgaussian.integrable
  have hExpNegXIntegrable : Integrable (fun omega => Real.exp (-X omega)) mu := by
    simpa [X] using hSubgaussian.integrable_exp_mul (-1)
  have hJensen : 1 <= mgf X mu (-1) := by
    have h := convexOn_exp.map_integral_le
      Real.continuousOn_exp isClosed_univ
      (ae_of_all mu fun _ => mem_univ _)
      hXIntegrable.neg hExpNegXIntegrable
    change Real.exp (integral (μ := mu) (fun omega => -X omega)) <=
      integral (μ := mu) (fun omega => Real.exp (-X omega)) at h
    rw [integral_neg,
      show integral (μ := mu) X = 0 by simpa [X] using hCentered] at h
    simpa [mgf] using h
  have hMeanAbs : |mean| <= A * H / D := by
    calc
      |mean| <= (A / D) * H := hMean
      _ = A * H / D := by ring
  constructor
  · rw [hRatioEq]
    have hExpMean : Real.exp (-(A * H / D)) <= Real.exp (-mean) := by
      apply Real.exp_le_exp.mpr
      have := neg_le_neg (le_trans (le_abs_self mean) hMeanAbs)
      linarith
    have hVarNonneg : 0 <= 2 * M ^ 2 * H ^ 2 / D := by positivity
    calc
      Real.exp (-(A * H / D + 2 * M ^ 2 * H ^ 2 / D)) <=
          Real.exp (-(A * H / D)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ <= Real.exp (-mean) := hExpMean
      _ <= Real.exp (-mean) * mgf X mu (-1) := by
        nlinarith [Real.exp_pos (-mean)]
  · rw [hRatioEq]
    have hExpMean : Real.exp (-mean) <= Real.exp (A * H / D) := by
      apply Real.exp_le_exp.mpr
      exact (neg_le_abs mean).trans hMeanAbs
    calc
      Real.exp (-mean) * mgf X mu (-1) <=
          Real.exp (A * H / D) * Real.exp (2 * M ^ 2 * H ^ 2 / D) := by
        gcongr
      _ = Real.exp (A * H / D + 2 * M ^ 2 * H ^ 2 / D) :=
        (Real.exp_add _ _).symm

/-- Bridge from the finite dependency-coloring theorem to the cavity
sub-Gaussian hypothesis consumed by `uniform_survival_fidelity`. -/
theorem cavity_subgaussian_of_dependency_coloring
    {Omega I K : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsZeroOrProbabilityMeasure mu]
    [Fintype I] [Fintype K] [DecidableEq K]
    (color : I -> K) (X : I -> Omega -> Real) (c : I -> NNReal)
    (scale H M D mean : Real) (Y : Omega -> Real)
    (hD : 0 < D)
    (hIndep : ∀ a, iIndepFun
      (fun i : Concentration.Fiber color a => X i) mu)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) mu)
    (hIdentify : (fun omega => Y omega - mean) =ᵐ[mu]
      (fun omega => scale * ∑ i, X i omega))
    (hProxy :
      ⟨scale ^ 2, sq_nonneg scale⟩ * (Fintype.card K * ∑ i, c i) <=
        (⟨4 * M ^ 2 * H ^ 2 / D, by
          exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg H)) hD.le⟩ : NNReal)) :
    HasSubgaussianMGF (fun omega => Y omega - mean)
      ⟨4 * M ^ 2 * H ^ 2 / D, by
        exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg H)) hD.le⟩ mu := by
  have hScaled := Concentration.dependencyGraph_scaled_subgaussian
    color X c hIndep hX scale
  exact Concentration.HasSubgaussianMGF.mono
    (hScaled.congr hIdentify.symm) hProxy

/-- One-sided lower tail needed in the large-hazard region. -/
theorem cavity_killing_lower_tail
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (A M D H mean : Real) (Y : Omega -> Real)
    (hM : 0 < M) (hD : fidelityThreshold A <= D)
    (hTailRegion : fidelityEta M * D < H)
    (hMean : |mean| <= (A / D) * H)
    (hSubgaussian : HasSubgaussianMGF (fun omega => Y omega - mean)
      ⟨4 * M ^ 2 * H ^ 2 / D, by
        have hDpos := (fidelityThreshold_pos A).trans_le hD
        positivity⟩ mu) :
    mu.real {omega | H + Y omega <= H / 2} <=
      Real.exp (-D / (128 * M ^ 2)) := by
  have hDpos : 0 < D := (fidelityThreshold_pos A).trans_le hD
  have hD4 : 4 * A <= D := degree_ge_four_mul_of_ge_threshold A D hD
  have hEtaDPos : 0 < fidelityEta M * D :=
    mul_pos (fidelityEta_pos M hM) hDpos
  have hHpos : 0 < H := hEtaDPos.trans hTailRegion
  have hMeanQuarter : |mean| <= H / 4 := by
    have hAD : A / D <= 1 / 4 := by
      apply (div_le_iff₀ hDpos).2
      nlinarith
    calc
      |mean| <= (A / D) * H := hMean
      _ <= (1 / 4) * H := by gcongr
      _ = H / 4 := by ring
  have hSubset : {omega | H + Y omega <= H / 2} <=
      {omega | H / 4 <= -(Y omega - mean)} := by
    intro omega homega
    have hmeanLower : -(H / 4) <= mean :=
      (neg_le_neg hMeanQuarter).trans (neg_abs_le mean)
    dsimp only [Set.mem_setOf_eq] at homega ⊢
    linarith
  have hChernoff := hSubgaussian.neg.measure_ge_le
    (show 0 <= H / 4 by positivity)
  calc
    mu.real {omega | H + Y omega <= H / 2} <=
        mu.real {omega | H / 4 <= -(Y omega - mean)} :=
      measureReal_mono hSubset
    _ <= Real.exp (-(H / 4) ^ 2 /
        (2 * (4 * M ^ 2 * H ^ 2 / D))) := by
      simpa using hChernoff
    _ = Real.exp (-D / (128 * M ^ 2)) := by
      apply congrArg Real.exp
      field_simp [ne_of_gt hM, ne_of_gt hDpos, ne_of_gt hHpos]
      ring

/-- Split a nonnegative killed intensity at half the target cumulative hazard. -/
theorem killed_survival_tail_split
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (H effective : Real) (Y : Omega -> Real)
    (hY : Measurable Y)
    (hKilling : ∀ᵐ omega ∂mu, 0 <= H + Y omega)
    (hEffective : effective = integral (μ := mu)
      (fun omega => Real.exp (-(H + Y omega)))) :
    effective <= Real.exp (-H / 2) +
      mu.real {omega | H + Y omega <= H / 2} := by
  let event : Set Omega := {omega | H + Y omega <= H / 2}
  have hEvent : MeasurableSet event := by
    exact measurableSet_le (measurable_const.add hY) measurable_const
  have hKilledMeas : AEStronglyMeasurable
      (fun omega => Real.exp (-(H + Y omega))) mu := by
    exact (measurable_const.add hY).neg.exp.aestronglyMeasurable
  have hKilledInt : Integrable
      (fun omega => Real.exp (-(H + Y omega))) mu := by
    refine Integrable.mono' (integrable_const (1 : Real)) hKilledMeas ?_
    filter_upwards [hKilling] with omega hW
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW)
  have hRightInt : Integrable
      (fun omega => Real.exp (-H / 2) + event.indicator (fun _ => (1 : Real)) omega) mu := by
    have hIndicator : Integrable (event.indicator (fun _ => (1 : Real))) mu :=
      (integrable_const (1 : Real)).indicator hEvent
    exact (integrable_const _).add hIndicator
  rw [hEffective]
  calc
    integral (μ := mu) (fun omega => Real.exp (-(H + Y omega))) <=
        integral (μ := mu) (fun omega =>
          Real.exp (-H / 2) + event.indicator (fun _ => (1 : Real)) omega) := by
      apply integral_mono_ae hKilledInt hRightInt
      filter_upwards [hKilling] with omega hW
      by_cases hmem : omega ∈ event
      · simp only [Set.indicator_of_mem hmem]
        have hExpNonneg := Real.exp_nonneg (-H / 2)
        have hOne := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW)
        linarith
      · simp [Set.indicator, hmem]
        have hnot : H / 2 < H + Y omega := by
          simpa [event] using hmem
        linarith
    _ = Real.exp (-H / 2) + mu.real event := by
      rw [integral_add]
      · simp [hEvent, Measure.real_def]
      · exact integrable_const _
      · exact (integrable_const _).indicator hEvent

/-- Pointwise fidelity estimate, uniform in the value of the cumulative target
hazard.  The assumptions are the exact cavity identities plus the centered
sub-Gaussian path-functional estimate. -/
theorem uniform_fidelity_pointwise
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (A M D H mean effective target : Real) (Y : Omega -> Real)
    (hA : 0 <= A) (hM : 0 < M) (hD : fidelityThreshold A <= D)
    (hH : 0 <= H) (hY : Measurable Y)
    (hMean : |mean| <= (A / D) * H)
    (hCentered : integral (μ := mu) (fun omega => Y omega - mean) = 0)
    (hSubgaussian : HasSubgaussianMGF (fun omega => Y omega - mean)
      ⟨4 * M ^ 2 * H ^ 2 / D, by
        have hDpos := (fidelityThreshold_pos A).trans_le hD
        positivity⟩ mu)
    (hKilling : ∀ᵐ omega ∂mu, 0 <= H + Y omega)
    (hFeynmanKac : effective = Real.exp (-H) *
      integral (μ := mu) (fun omega => Real.exp (-Y omega)))
    (hKilled : effective = integral (μ := mu)
      (fun omega => Real.exp (-(H + Y omega))))
    (hTarget : target = Real.exp (-H)) :
    |effective - target| <= fidelityConstant A M / D := by
  have hDpos : 0 < D := (fidelityThreshold_pos A).trans_le hD
  have hRatio := cavity_ratio_bounds_of_subgaussian mu A M D H mean Y
    hDpos hMean hCentered hSubgaussian
  by_cases hBulk : H <= fidelityEta M * D
  · have h := bulk_fidelity_bound A M D H
      (integral (μ := mu) (fun omega => Real.exp (-Y omega))) effective target
      hA hM hD hH hBulk hFeynmanKac hTarget hRatio.1 hRatio.2
    exact h.trans (div_le_div_of_nonneg_right (by
      unfold fidelityConstant
      have hEta := fidelityEta_pos M hM
      have hMSq := sq_nonneg M
      have hA0 := hA
      have hInv : 0 <= 3 / fidelityEta M := by positivity
      nlinarith) hDpos.le)
  · have hTailRegion : fidelityEta M * D < H := lt_of_not_ge hBulk
    have hLowerTail := cavity_killing_lower_tail mu A M D H mean Y hM hD
      hTailRegion hMean hSubgaussian
    have hSplit := killed_survival_tail_split mu H effective Y hY hKilling hKilled
    have hEffectiveTail : effective <=
        Real.exp (-H / 2) + Real.exp (-D / (128 * M ^ 2)) :=
      hSplit.trans (add_le_add le_rfl hLowerTail)
    have hEffectiveNonneg : 0 <= effective := by
      rw [hKilled]
      exact integral_nonneg fun _ => Real.exp_nonneg _
    have h := tail_fidelity_bound A M D H effective target hM hD
      hTailRegion hEffectiveNonneg hTarget hEffectiveTail
    exact h.trans (div_le_div_of_nonneg_right (by
      unfold fidelityConstant
      nlinarith [hA, sq_nonneg M]) hDpos.le)

/-- KS distance restricted to the natural nonnegative time domain of survival
functions. -/
noncomputable def survivalKSDistance (S1 S2 : Real -> Real) : Real :=
  sSup {x : Real | ∃ t : Real, 0 <= t /\ x = |S1 t - S2 t|}

theorem survivalKSDistance_le_of_forall
    (S1 S2 : Real -> Real) (C : Real)
    (h : ∀ t, 0 <= t -> |S1 t - S2 t| <= C) :
    survivalKSDistance S1 S2 <= C := by
  unfold survivalKSDistance
  apply csSup_le
  · exact ⟨|S1 0 - S2 0|, 0, le_rfl, rfl⟩
  · rintro x ⟨t, ht, rfl⟩
    exact h t ht

/-- Uniform `O(D^-1)` survival fidelity.  This is the supplied-cavity-law form
of the manuscript's `thm:KS-rate`; no final fidelity bound is assumed. -/
theorem uniform_survival_fidelity
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (A M D : Real)
    (H mean effective target : Real -> Real) (Y : Real -> Omega -> Real)
    (hA : 0 <= A) (hM : 0 < M) (hD : fidelityThreshold A <= D)
    (hH : ∀ t, 0 <= t -> 0 <= H t)
    (hY : ∀ t, 0 <= t -> Measurable (Y t))
    (hMean : ∀ t, 0 <= t -> |mean t| <= (A / D) * H t)
    (hCentered : ∀ t, 0 <= t ->
      integral (μ := mu) (fun omega => Y t omega - mean t) = 0)
    (hSubgaussian : ∀ t, 0 <= t ->
      HasSubgaussianMGF (fun omega => Y t omega - mean t)
        ⟨4 * M ^ 2 * (H t) ^ 2 / D, by
          have hDpos := (fidelityThreshold_pos A).trans_le hD
          positivity⟩ mu)
    (hKilling : ∀ t, 0 <= t -> ∀ᵐ omega ∂mu, 0 <= H t + Y t omega)
    (hFeynmanKac : ∀ t, 0 <= t -> effective t = Real.exp (-H t) *
      integral (μ := mu) (fun omega => Real.exp (-Y t omega)))
    (hKilled : ∀ t, 0 <= t -> effective t = integral (μ := mu)
      (fun omega => Real.exp (-(H t + Y t omega))))
    (hTarget : ∀ t, 0 <= t -> target t = Real.exp (-H t)) :
    survivalKSDistance effective target <= fidelityConstant A M / D := by
  apply survivalKSDistance_le_of_forall
  intro t ht
  exact uniform_fidelity_pointwise mu A M D (H t) (mean t) (effective t)
    (target t) (Y t) hA hM hD (hH t ht) (hY t ht) (hMean t ht)
    (hCentered t ht) (hSubgaussian t ht) (hKilling t ht)
    (hFeynmanKac t ht) (hKilled t ht) (hTarget t ht)

end Renewal
