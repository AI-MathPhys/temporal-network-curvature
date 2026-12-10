import Renewal.FinitePDMPClock
import Renewal.FinitePDMPRealTime
import Renewal.PoissonExponentialBounds

/-!
# Exponential tails for the constructed uniformization clock

The bounded finite PDMP already has a kernel-checked identification of its
complete gap process with independent exponential coordinates. This file
adds the Laplace transform, finite-prefix Chernoff bound, and its transfer
to the physical timestamps of the actual timed candidate trajectory.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Renewal.FinitePDMP

theorem integral_exp_neg_mul_expMeasure
    (r θ : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-θ * x) ∂expMeasure r = r / (r + θ) := by
  unfold expMeasure gammaMeasure
  have hpdf : Measurable (gammaPDF 1 r) := by
    simpa only [gammaPDF] using
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 r)
    hpdf (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  have heq :
      (fun x : ℝ => (gammaPDF 1 r x).toReal * Real.exp (-θ * x)) =
        (Set.Ici 0).indicator
          (fun x : ℝ => r * Real.exp (-((r + θ) * x))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx),
        gammaPDF_of_nonneg hx]
      rw [ENNReal.toReal_ofReal (by positivity)]
      norm_num [Real.rpow_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
      have hneg : x < 0 := lt_of_not_ge hx
      simp [gammaPDF_of_neg hneg]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ici]
  rw [integral_Ici_eq_integral_Ioi]
  rw [MeasureTheory.integral_const_mul]
  rw [show (fun x : ℝ => Real.exp (-((r + θ) * x))) =
      fun x => x ^ ((1 : ℝ) - 1) * Real.exp (-((r + θ) * x)) by
    funext x
    norm_num]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num)
    (add_pos_of_pos_of_nonneg hr hθ)]
  norm_num [Real.Gamma_ofNat_eq_factorial]
  rfl

theorem mgf_neg_id_expMeasure
    (r θ : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) :
    mgf (fun x : ℝ => -x) (expMeasure r) θ = r / (r + θ) := by
  rw [mgf]
  convert integral_exp_neg_mul_expMeasure r θ hr hθ using 1 with x
  congr 1
  ring_nf

theorem canonicalExponentialClock_prefix_independent
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    iIndepFun (fun i : Fin n =>
      fun gap : ℕ → ℝ => gap i) (Measure.infinitePi (fun _ : ℕ => expMeasure r)) := by
  let family : ℕ → Measure ℝ := fun _ => expMeasure r
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  have hall :
      iIndepFun (fun i : ℕ => fun gap : ℕ → ℝ => gap i)
        (Measure.infinitePi family) := by
    simpa [family] using
      (iIndepFun_infinitePi (P := family)
        (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id))
  exact iIndepFun.precomp Fin.val_injective hall

theorem canonicalExponentialClock_coordinate_hasLaw
    (r : ℝ) (hr : 0 < r) (i : ℕ) :
    HasLaw (fun gap : ℕ → ℝ => gap i) (expMeasure r)
      (Measure.infinitePi (fun _ : ℕ => expMeasure r)) := by
  let family : ℕ → Measure ℝ := fun _ => expMeasure r
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  simpa [family] using
    (measurePreserving_eval_infinitePi family i).hasLaw

theorem integrable_exp_neg_coordinate
    (r θ : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) :
    Integrable (fun x : ℝ => Real.exp (θ * -x)) (expMeasure r) := by
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  refine (integrable_const (1 : ℝ)).mono (by fun_prop) ?_
  filter_upwards [ae_expMeasure_pos r hr] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  norm_num
  exact mul_nonneg hθ hx.le

theorem exponential_candidateTime_lower_tail
    (r θ T : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure r)).real
        {gap : ℕ → ℝ | candidateTime gap n ≤ T} ≤
      Real.exp (θ * T) * (r / (r + θ)) ^ n := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure r)
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P := inferInstance
  let X : Fin n → (ℕ → ℝ) → ℝ := fun i gap => -gap i
  have hindep : iIndepFun X P := by
    have hbase := canonicalExponentialClock_prefix_independent r hr n
    exact hbase.comp (fun _ : Fin n => fun x : ℝ => -x)
      (fun _ => measurable_id.neg)
  have hmeas : ∀ i : Fin n, Measurable (X i) :=
    fun _ => (measurable_pi_apply _).neg
  have hcoord (i : Fin n) :
      mgf (X i) P θ = r / (r + θ) := by
    rw [mgf]
    have hlaw := canonicalExponentialClock_coordinate_hasLaw r hr i
    have hint := hlaw.integral_comp
      (f := fun x : ℝ => Real.exp (θ * -x)) (by fun_prop)
    change (∫ gap, Real.exp (θ * -gap i) ∂P) = _
    calc
      (∫ gap, Real.exp (θ * -gap i) ∂P) =
          ∫ x, Real.exp (θ * -x) ∂expMeasure r := by
            simpa [P, Function.comp_def] using hint
      _ = r / (r + θ) :=
        by
          convert integral_exp_neg_mul_expMeasure r θ hr hθ using 1 with x
          congr 1
          ring_nf
  have htotalInt :
      Integrable (fun gap => Real.exp (θ * (∑ i : Fin n, X i) gap)) P := by
    apply hindep.integrable_exp_mul_sum hmeas
    intro i _
    have hlaw := canonicalExponentialClock_coordinate_hasLaw r hr i
    have hbase := integrable_exp_neg_coordinate r θ hr hθ
    have hbaseMap :
        Integrable (fun x : ℝ => Real.exp (θ * -x))
          (P.map (fun gap : ℕ → ℝ => gap i)) := by
      rw [hlaw.map_eq]
      exact hbase
    simpa [X, Function.comp_def] using
      hbaseMap.comp_aemeasurable hlaw.aemeasurable
  have hmgf :
      mgf (∑ i : Fin n, X i) P θ = (r / (r + θ)) ^ n := by
    rw [hindep.mgf_sum hmeas Finset.univ]
    simp_rw [hcoord]
    simp [div_pow]
  have hchernoff := measure_ge_le_exp_mul_mgf
    (X := ∑ i : Fin n, X i) (-T) hθ htotalInt
  have hset :
      {gap : ℕ → ℝ | candidateTime gap n ≤ T} =
        {gap : ℕ → ℝ | -T ≤ (∑ i : Fin n, X i) gap} := by
    ext gap
    simp only [Set.mem_setOf_eq]
    simp only [X, Finset.sum_apply]
    change candidateTime gap n ≤ T ↔
      -T ≤ ∑ i : Fin n, -gap i
    rw [show (∑ i : Fin n, -gap i) = -candidateTime gap n by
      rw [Finset.sum_neg_distrib, candidateTime,
        Fin.sum_univ_eq_sum_range]]
    exact neg_le_neg_iff.symm
  change P.real {gap : ℕ → ℝ | candidateTime gap n ≤ T} ≤ _
  rw [hset]
  calc
    P.real {gap : ℕ → ℝ | -T ≤ (∑ i : Fin n, X i) gap} ≤
        Real.exp (-θ * -T) *
          mgf (∑ i : Fin n, X i) P θ := hchernoff
    _ = Real.exp (θ * T) * (r / (r + θ)) ^ n := by
      rw [hmgf]
      congr 2
      ring

/-- Logarithmic form of the clock tail. The exponent is the finite-prefix
large-deviation bound for seeing the `n`th candidate before time `T`. -/
theorem exponential_candidateTime_lower_tail_exp
    (r θ T : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure r)).real
        {gap : ℕ → ℝ | candidateTime gap n ≤ T} ≤
      Real.exp (θ * T - (n : ℝ) * Real.log (1 + θ / r)) := by
  refine (exponential_candidateTime_lower_tail r θ T hr hθ n).trans_eq ?_
  have hratio : 0 < 1 + θ / r := by positivity
  have hbase :
      r / (r + θ) = Real.exp (-Real.log (1 + θ / r)) := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [hr.ne']
  rw [hbase, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Sum of `n` consecutive exponential gaps starting at coordinate `m`. -/
def shiftedCandidateTime
    (gap : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i : Fin n, gap (m + i)

theorem measurable_shiftedCandidateTime (m n : ℕ) :
    Measurable
      (fun gap : ℕ → ℝ => shiftedCandidateTime gap m n) := by
  unfold shiftedCandidateTime
  fun_prop

theorem shiftedCandidateTime_eq_candidateTime_sub
    (gap : ℕ → ℝ) (m n : ℕ) :
    shiftedCandidateTime gap m n =
      candidateTime gap (m + n) - candidateTime gap m := by
  unfold shiftedCandidateTime
  rw [show
    (∑ i : Fin n, gap (m + i)) =
      ∑ i ∈ Finset.range n, gap (m + i) by
        exact Fin.sum_univ_eq_sum_range
          (fun i : ℕ => gap (m + i)) n]
  unfold candidateTime
  rw [Finset.sum_range_add]
  ring

theorem shiftedCandidateTime_markedRecordTrajectoryGap
    {V : Type*} {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) (m n : ℕ) :
    shiftedCandidateTime
        (markedRecordTrajectoryGap path) m n =
      (markedPostSkeleton path (m + n)).2 -
        (markedPostSkeleton path m).2 := by
  rw [shiftedCandidateTime_eq_candidateTime_sub,
    candidateTime_markedRecordTrajectoryGap,
    candidateTime_markedRecordTrajectoryGap]
  simp only [markedPostSkeleton]
  ring

/-- Any shifted block of `n` canonical exponential gaps has the same
Chernoff lower-tail bound as the initial block. -/
theorem exponential_shiftedCandidateTime_lower_tail
    (r θ T : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ)
    (m n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure r)).real
        {gap : ℕ → ℝ |
          shiftedCandidateTime gap m n ≤ T} ≤
      Real.exp (θ * T) * (r / (r + θ)) ^ n := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure r)
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P := inferInstance
  let index : Fin n → ℕ := fun i => m + i
  have hindex : Function.Injective index := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  let X : Fin n → (ℕ → ℝ) → ℝ :=
    fun i gap => -gap (index i)
  have hindep : iIndepFun X P := by
    let family : ℕ → Measure ℝ := fun _ => expMeasure r
    have hall :
        iIndepFun
          (fun i : ℕ => fun gap : ℕ → ℝ => gap i)
          (Measure.infinitePi family) := by
      simpa [family] using
        (iIndepFun_infinitePi (P := family)
          (X := fun _ : ℕ => (id : ℝ → ℝ))
          (fun _ => measurable_id))
    have hselected :=
      iIndepFun.precomp hindex hall
    exact hselected.comp
      (fun _ : Fin n => fun x : ℝ => -x)
      (fun _ => measurable_id.neg)
  have hmeas : ∀ i : Fin n, Measurable (X i) :=
    fun _ => (measurable_pi_apply _).neg
  have hcoord (i : Fin n) :
      mgf (X i) P θ = r / (r + θ) := by
    rw [mgf]
    have hlaw :=
      canonicalExponentialClock_coordinate_hasLaw
        r hr (index i)
    have hint := hlaw.integral_comp
      (f := fun x : ℝ => Real.exp (θ * -x))
      (by fun_prop)
    change
      (∫ gap, Real.exp (θ * -gap (index i)) ∂P) =
        r / (r + θ)
    calc
      (∫ gap, Real.exp (θ * -gap (index i)) ∂P) =
          ∫ x, Real.exp (θ * -x) ∂expMeasure r := by
        simpa [P, Function.comp_def] using hint
      _ = r / (r + θ) := by
        convert integral_exp_neg_mul_expMeasure
          r θ hr hθ using 1 with x
        congr 1
        ring_nf
  have htotalInt :
      Integrable
        (fun gap =>
          Real.exp (θ * (∑ i : Fin n, X i) gap)) P := by
    apply hindep.integrable_exp_mul_sum hmeas
    intro i _
    have hlaw :=
      canonicalExponentialClock_coordinate_hasLaw
        r hr (index i)
    have hbase :=
      integrable_exp_neg_coordinate r θ hr hθ
    have hbaseMap :
        Integrable
          (fun x : ℝ => Real.exp (θ * -x))
          (P.map (fun gap : ℕ → ℝ => gap (index i))) := by
      rw [hlaw.map_eq]
      exact hbase
    simpa [X, Function.comp_def] using
      hbaseMap.comp_aemeasurable hlaw.aemeasurable
  have hmgf :
      mgf (∑ i : Fin n, X i) P θ =
        (r / (r + θ)) ^ n := by
    rw [hindep.mgf_sum hmeas Finset.univ]
    simp_rw [hcoord]
    simp [div_pow]
  have hchernoff :=
    measure_ge_le_exp_mul_mgf
      (X := ∑ i : Fin n, X i) (-T) hθ htotalInt
  have hset :
      {gap : ℕ → ℝ |
          shiftedCandidateTime gap m n ≤ T} =
        {gap : ℕ → ℝ |
          -T ≤ (∑ i : Fin n, X i) gap} := by
    ext gap
    simp only [Set.mem_setOf_eq, X, Finset.sum_apply]
    change shiftedCandidateTime gap m n ≤ T ↔
      -T ≤ ∑ i : Fin n, -gap (m + i)
    rw [show
      (∑ i : Fin n, -gap (m + i)) =
        -shiftedCandidateTime gap m n by
      rw [Finset.sum_neg_distrib]
      rfl]
    exact neg_le_neg_iff.symm
  change
    P.real
        {gap : ℕ → ℝ |
          shiftedCandidateTime gap m n ≤ T} ≤ _
  rw [hset]
  calc
    P.real
        {gap : ℕ → ℝ |
          -T ≤ (∑ i : Fin n, X i) gap} ≤
      Real.exp (-θ * -T) *
        mgf (∑ i : Fin n, X i) P θ :=
      hchernoff
    _ = Real.exp (θ * T) *
        (r / (r + θ)) ^ n := by
      rw [hmgf]
      congr 2
      ring

/-- Logarithmic form of the shifted-block clock bound. -/
theorem exponential_shiftedCandidateTime_lower_tail_exp
    (r θ T : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ)
    (m n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure r)).real
        {gap : ℕ → ℝ |
          shiftedCandidateTime gap m n ≤ T} ≤
      Real.exp
        (θ * T -
          (n : ℝ) * Real.log (1 + θ / r)) := by
  refine
    (exponential_shiftedCandidateTime_lower_tail
      r θ T hr hθ m n).trans_eq ?_
  have hratio : 0 < 1 + θ / r := by positivity
  have hbase :
      r / (r + θ) =
        Real.exp (-Real.log (1 + θ / r)) := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [hr.ne']
  rw [hbase, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Shifted-block clock tail transferred to the actual marked candidate
trajectory. -/
theorem boundedUniformizedMarkedRecordTrajectory_shifted_time_lower_tail_exp
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ)
    (θ T : ℝ) (hθ : 0 ≤ θ) (m n : ℕ) :
    (boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial).real
        {path |
          (markedPostSkeleton path (m + n)).2 -
              (markedPostSkeleton path m).2 ≤ T} ≤
      Real.exp
        (θ * T -
          (n : ℝ) * Real.log (1 + θ / Λ)) := by
  let μ :=
    boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure Λ)
  let gap :=
    fun path : ℕ → TimedCandidateRecord V H =>
      markedRecordTrajectoryGap path
  have hgapLaw :
      μ.map gap = P := by
    simpa [μ, P, gap] using
      (boundedUniformizedMarkedRecordTrajectory_gap_law
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial)
  have hevent :
      μ.real
          {path |
            shiftedCandidateTime (gap path) m n ≤ T} =
        (μ.map gap).real
          {gaps |
            shiftedCandidateTime gaps m n ≤ T} := by
    have hwindow :
        MeasurableSet
          {gaps : ℕ → ℝ |
            shiftedCandidateTime gaps m n ≤ T} :=
      measurableSet_le
        (measurable_shiftedCandidateTime m n)
        measurable_const
    symm
    exact map_measureReal_apply_of_aemeasurable
      (μ := μ) (f := gap)
      (measurable_pi_iff.2 fun k =>
        measurable_markedRecordTrajectoryGap k).aemeasurable
      hwindow
  change μ.real
      {path |
        (markedPostSkeleton path (m + n)).2 -
            (markedPostSkeleton path m).2 ≤ T} ≤ _
  have hset :
      {path |
        (markedPostSkeleton path (m + n)).2 -
            (markedPostSkeleton path m).2 ≤ T} =
        {path |
          shiftedCandidateTime (gap path) m n ≤ T} := by
    ext path
    simp only [Set.mem_setOf_eq, gap]
    rw [shiftedCandidateTime_markedRecordTrajectoryGap]
  rw [hset, hevent, hgapLaw]
  exact exponential_shiftedCandidateTime_lower_tail_exp
    Λ θ T hΛ hθ m n

/-- Finite union bound for excessive candidate density in any shifted
proposal block whose starting index is at most `M`. -/
theorem boundedUniformizedMarkedRecordTrajectory_shifted_block_union_exp
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (Mbound Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ Mbound)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal :
      totalIntensityBound H coefficient Mbound ≤ Λ)
    (initial : V → ℝ)
    (θ δ : ℝ) (hθ : 0 ≤ θ) (M N : ℕ) :
    let μ :=
      boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    μ.real
        (⋃ m : Fin (M + 1),
          {path |
            (markedPostSkeleton path (m + N)).2 -
                (markedPostSkeleton path m).2 ≤ δ}) ≤
      (M + 1 : ℕ) *
        Real.exp
          (θ * δ -
            (N : ℝ) * Real.log (1 + θ / Λ)) := by
  dsimp only
  let μ :=
    boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  calc
    μ.real
        (⋃ m : Fin (M + 1),
          {path |
            (markedPostSkeleton path (m + N)).2 -
                (markedPostSkeleton path m).2 ≤ δ}) ≤
      ∑ _m : Fin (M + 1),
        Real.exp
          (θ * δ -
            (N : ℝ) * Real.log (1 + θ / Λ)) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      gcongr with m
      exact
        boundedUniformizedMarkedRecordTrajectory_shifted_time_lower_tail_exp
          H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
            hhazardMeasurable hglobal initial θ δ hθ m N
    _ =
      (M + 1 : ℕ) *
        Real.exp
          (θ * δ -
            (N : ℝ) * Real.log (1 + θ / Λ)) := by
      simp

theorem boundedUniformizedTimedCandidateTrajectory_time_lower_tail
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (θ T : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial).real
        {path | (path n).2 ≤ T} ≤
      Real.exp (θ * T) * (Λ / (Λ + θ)) ^ n := by
  let μ :=
    boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure Λ)
  have htime := boundedUniformizedTimedCandidateTrajectory_time_law
    H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
      hglobal initial
  have hfullMeas :
      Measurable (fun path : ℕ → TimedAgeState V => fun n => (path n).2) := by
    fun_prop
  have hcoordLaw :
      μ.map (fun path => (path n).2) =
        P.map (fun gap => candidateTime gap n) := by
    calc
      μ.map (fun path => (path n).2) =
          (μ.map (fun path => fun k => (path k).2)).map
            (fun time => time n) := by
              rw [Measure.map_map (measurable_pi_apply n) hfullMeas]
              congr 1
      _ = ((P.map candidateTime).map (fun time => time n)) := by
        rw [htime]
      _ = P.map (fun gap => candidateTime gap n) := by
        rw [Measure.map_map]
        · rfl
        · fun_prop
        · exact measurable_candidateTime_path
  have hμEvent :
      μ.real {path | (path n).2 ≤ T} =
        (μ.map (fun path => (path n).2)).real {time | time ≤ T} := by
    symm
    exact map_measureReal_apply_of_aemeasurable
      (measurable_snd.comp (measurable_pi_apply n)).aemeasurable
      measurableSet_Iic
  have hPEvent :
      (P.map (fun gap => candidateTime gap n)).real {time | time ≤ T} =
        P.real {gap | candidateTime gap n ≤ T} := by
    exact map_measureReal_apply_of_aemeasurable
      ((measurable_pi_apply n).comp measurable_candidateTime_path).aemeasurable
      measurableSet_Iic
  change μ.real {path | (path n).2 ≤ T} ≤ _
  rw [hμEvent, hcoordLaw, hPEvent]
  exact exponential_candidateTime_lower_tail Λ θ T hΛ hθ n

/-- Exponential form of the candidate-count bound for the actual constructed
timed PDMP trajectory. -/
theorem boundedUniformizedTimedCandidateTrajectory_time_lower_tail_exp
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (θ T : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial).real
        {path | (path n).2 ≤ T} ≤
      Real.exp (θ * T - (n : ℝ) * Real.log (1 + θ / Λ)) := by
  refine (boundedUniformizedTimedCandidateTrajectory_time_lower_tail
    H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
      hglobal initial θ T hθ n).trans_eq ?_
  have hratio : 0 < 1 + θ / Λ := by positivity
  have hbase :
      Λ / (Λ + θ) = Real.exp (-Real.log (1 + θ / Λ)) := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [hΛ.ne']
  rw [hbase, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

end Renewal.FinitePDMP
