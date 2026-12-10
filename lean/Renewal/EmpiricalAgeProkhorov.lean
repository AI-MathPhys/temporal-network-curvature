import Renewal.EmpiricalAgeMeasurePath
import Renewal.FinitePDMPCandidateCounts
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Quantitative weak-metric estimates for empirical ages

The weak topology used by the empirical-age path is metrized concretely by
the Lévy--Prokhorov distance.  This file proves the coupling estimate needed
for deterministic aging: pushforwards of one probability law under
pointwise-close maps are close in Lévy--Prokhorov distance.
-/

open Set MeasureTheory

namespace Renewal.EmpiricalAgeMeasurePath

/-- Probability measures equipped with Mathlib's explicit
Lévy--Prokhorov metric. -/
abbrev LevyProbabilityMeasure :=
  LevyProkhorov (ProbabilityMeasure ℝ)

/-- The empirical age law in the explicit Lévy--Prokhorov metric model. -/
noncomputable def empiricalAgeLevyProbabilityMeasure
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ) :
    LevyProbabilityMeasure :=
  LevyProkhorov.ofMeasure
    (empiricalAgeProbabilityMeasure d hd ages)

@[simp] theorem empiricalAgeLevyProbabilityMeasure_toMeasure
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ) :
    (empiricalAgeLevyProbabilityMeasure d hd ages).toMeasure =
      empiricalAgeProbabilityMeasure d hd ages := rfl

/-- Coupling bound for the Lévy--Prokhorov distance.  A common source
probability measure and a pointwise displacement at most `δ` give
Prokhorov distance at most `δ`. -/
theorem levyProkhorovDist_map_le_of_pointwise_dist_le
    {I Y : Type*} [MeasurableSpace I]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Measure I) [IsProbabilityMeasure P]
    (first second : I → Y)
    (hfirst : Measurable first) (hsecond : Measurable second)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, dist (first i) (second i) ≤ δ) :
    levyProkhorovDist (P.map first) (P.map second) ≤ δ := by
  letI : IsProbabilityMeasure (P.map first) :=
    Measure.isProbabilityMeasure_map hfirst.aemeasurable
  letI : IsProbabilityMeasure (P.map second) :=
    Measure.isProbabilityMeasure_map hsecond.aemeasurable
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hδε hB
  rw [Measure.map_apply hfirst hB,
    Measure.map_apply hsecond Metric.isOpen_thickening.measurableSet]
  calc
    P (first ⁻¹' B) ≤
        P (second ⁻¹' Metric.thickening ε B) := by
      apply measure_mono
      intro i hi
      change second i ∈ Metric.thickening ε B
      rw [Metric.mem_thickening_iff]
      exact ⟨first i, hi, by
        simpa [dist_comm] using (hclose i).trans_lt hδε⟩
    _ ≤ P (second ⁻¹' Metric.thickening ε B) + ENNReal.ofReal ε :=
      le_add_right le_rfl

/-- Exceptional-set coupling bound.  The two maps may be arbitrary on a
set of source mass at most `δ`; off that set their displacement is at most
`δ`. -/
theorem levyProkhorovDist_map_le_of_pointwise_dist_le_off
    {I Y : Type*} [MeasurableSpace I]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Measure I) [IsProbabilityMeasure P]
    (first second : I → Y)
    (hfirst : Measurable first) (hsecond : Measurable second)
    (bad : Set I) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbad : P bad ≤ ENNReal.ofReal δ)
    (hclose : ∀ i ∉ bad, dist (first i) (second i) ≤ δ) :
    levyProkhorovDist (P.map first) (P.map second) ≤ δ := by
  letI : IsProbabilityMeasure (P.map first) :=
    Measure.isProbabilityMeasure_map hfirst.aemeasurable
  letI : IsProbabilityMeasure (P.map second) :=
    Measure.isProbabilityMeasure_map hsecond.aemeasurable
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hδε hB
  rw [Measure.map_apply hfirst hB,
    Measure.map_apply hsecond Metric.isOpen_thickening.measurableSet]
  calc
    P (first ⁻¹' B) ≤
        P ((second ⁻¹' Metric.thickening ε B) ∪ bad) := by
      apply measure_mono
      intro i hi
      by_cases hibad : i ∈ bad
      · exact Or.inr hibad
      · left
        change second i ∈ Metric.thickening ε B
        rw [Metric.mem_thickening_iff]
        exact ⟨first i, hi, by
          simpa [dist_comm] using
            (hclose i hibad).trans_lt hδε⟩
    _ ≤ P (second ⁻¹' Metric.thickening ε B) + P bad :=
      measure_union_le _ _
    _ ≤ P (second ⁻¹' Metric.thickening ε B) +
        ENNReal.ofReal δ :=
      add_le_add le_rfl hbad
    _ ≤ P (second ⁻¹' Metric.thickening ε B) +
        ENNReal.ofReal ε := by
      gcongr

/-- The empirical law of a uniformly aged vector moves at speed at most
one in Lévy--Prokhorov distance. -/
theorem levyProkhorovDist_empiricalAge_ageFlow_le
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ) (s t : ℝ) :
    levyProkhorovDist
        (empiricalAgeProbabilityMeasure d hd
          (fun i => ages i + s) : Measure ℝ)
        (empiricalAgeProbabilityMeasure d hd
          (fun i => ages i + t) : Measure ℝ) ≤
      |s - t| := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P : Measure (Fin d) := (PMF.uniformOfFintype (Fin d)).toMeasure
  change
    levyProkhorovDist
        (P.map (fun i => ages i + s))
        (P.map (fun i => ages i + t)) ≤
      |s - t|
  apply levyProkhorovDist_map_le_of_pointwise_dist_le
    P (fun i => ages i + s) (fun i => ages i + t)
      (measurable_of_finite _) (measurable_of_finite _)
      |s - t| (abs_nonneg _)
  intro i
  rw [Real.dist_eq]
  ring_nf
  exact le_rfl

/-- Resetting one hyperedge moves only its uniform empirical mass.  Its
Lévy--Prokhorov cost is therefore at most `|edge| / d`, independently of
the reset ages. -/
theorem levyProkhorovDist_empiricalAge_resetEdge_le
    (d : ℕ) (hd : 0 < d) [DecidableEq (Fin d)]
    (edge : Hyperedge (Fin d)) (ages : Fin d → ℝ) :
    levyProkhorovDist
        (empiricalAgeProbabilityMeasure d hd ages : Measure ℝ)
        (empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.resetEdge edge ages) : Measure ℝ) ≤
      (edge.card : ℝ) / d := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P : Measure (Fin d) := (PMF.uniformOfFintype (Fin d)).toMeasure
  change
    levyProkhorovDist
        (P.map ages)
        (P.map (FinitePDMP.resetEdge edge ages)) ≤
      (edge.card : ℝ) / d
  apply levyProkhorovDist_map_le_of_pointwise_dist_le_off
    P ages (FinitePDMP.resetEdge edge ages)
      (measurable_of_finite _) (measurable_of_finite _)
      (edge : Set (Fin d)) ((edge.card : ℝ) / d)
  · positivity
  · have hedgeMeasurable :
        MeasurableSet (edge : Set (Fin d)) :=
      MeasurableSet.of_discrete
    rw [PMF.toMeasure_uniformOfFintype_apply
      (s := (edge : Set (Fin d))) hedgeMeasurable]
    have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
    simp [Fintype.card_coe, Fintype.card_fin,
      ENNReal.ofReal_div_of_pos hdreal]
  · intro i hi
    have hi' : i ∉ edge := hi
    change
      dist (ages i) (if i ∈ edge then 0 else ages i) ≤
        (edge.card : ℝ) / d
    rw [if_neg hi', dist_self]
    positivity

/-- A marked proposal on a hypergraph with edge size at most `K` moves the
empirical age law by at most `K / d` in Lévy--Prokhorov distance.  Rejected
proposals have zero cost. -/
theorem levyProkhorovDist_empiricalAge_applyMark_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (mark : Option ↥H) (ages : Fin d → ℝ) :
    levyProkhorovDist
        (empiricalAgeProbabilityMeasure d hd ages : Measure ℝ)
        (empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.applyMark mark ages) : Measure ℝ) ≤
      (K : ℝ) / d := by
  cases mark with
  | none =>
      rw [show FinitePDMP.applyMark none ages = ages by
        simp [FinitePDMP.applyMark],
        levyProkhorovDist_self]
      positivity
  | some edge =>
      have hbase :=
        levyProkhorovDist_empiricalAge_resetEdge_le
          d hd (edge : Hyperedge (Fin d)) ages
      exact hbase.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast hcard edge) (Nat.cast_nonneg d))

/-- Metric form of the unit-speed aging estimate. -/
theorem dist_empiricalAgeLevy_ageFlow_le
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ) (s t : ℝ) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (fun i => ages i + s))
        (empiricalAgeLevyProbabilityMeasure d hd
          (fun i => ages i + t)) ≤
      |s - t| := by
  exact levyProkhorovDist_empiricalAge_ageFlow_le
    d hd ages s t

/-- Metric form of the hyperedge-mark jump estimate. -/
theorem dist_empiricalAgeLevy_applyMark_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (mark : Option ↥H) (ages : Fin d → ℝ) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd ages)
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.applyMark mark ages)) ≤
      (K : ℝ) / d := by
  exact levyProkhorovDist_empiricalAge_applyMark_le
    hd H hcard mark ages

/-- Exact pathwise Lévy--Prokhorov budget along a consistent marked
proposal prefix: physical aging costs elapsed time and each hyperedge mark
costs at most `K/d`. -/
theorem dist_empiricalAgeLevy_markedPostSkeleton_sub_initial_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hstrict :
      StrictMono
        (fun n => (FinitePDMP.markedPostSkeleton path n).2))
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (n : ℕ) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path n).1)
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path 0).1) ≤
      ((FinitePDMP.markedPostSkeleton path n).2 -
          (FinitePDMP.markedPostSkeleton path 0).2) +
        ((K : ℝ) / d) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      let current :=
        (FinitePDMP.markedPostSkeleton path n).1
      let gap :=
        (FinitePDMP.markedPostSkeleton path (n + 1)).2 -
          (FinitePDMP.markedPostSkeleton path n).2
      let flowed := FinitePDMP.ageFlow current gap
      have htime :
          (FinitePDMP.markedPostSkeleton path n).2 <
            (FinitePDMP.markedPostSkeleton path (n + 1)).2 :=
        hstrict (Nat.lt_succ_self n)
      have hflow :
          dist
              (empiricalAgeLevyProbabilityMeasure d hd current)
              (empiricalAgeLevyProbabilityMeasure d hd flowed) ≤
            gap := by
        have h :=
          dist_empiricalAgeLevy_ageFlow_le
            d hd current 0 gap
        simpa [flowed, FinitePDMP.ageFlow, gap,
          abs_of_neg (sub_neg.mpr htime)] using h
      have hmark :
          dist
              (empiricalAgeLevyProbabilityMeasure d hd flowed)
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.applyMark
                  (FinitePDMP.timedCandidateRecordMark
                    (path (n + 1))) flowed)) ≤
            (K : ℝ) / d :=
        dist_empiricalAgeLevy_applyMark_le
          hd H hcard
            (FinitePDMP.timedCandidateRecordMark (path (n + 1)))
            flowed
      have hnext :
          (FinitePDMP.markedPostSkeleton path (n + 1)).1 =
            FinitePDMP.applyMark
              (FinitePDMP.timedCandidateRecordMark (path (n + 1)))
              flowed := by
        simpa [flowed, current, gap] using hconsistent n
      have hstep :
          dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path (n + 1)).1)
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path n).1) ≤
            gap + (K : ℝ) / d := by
        rw [hnext]
        calc
          dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.applyMark
                  (FinitePDMP.timedCandidateRecordMark
                    (path (n + 1))) flowed))
              (empiricalAgeLevyProbabilityMeasure d hd current) ≤
            dist
                (empiricalAgeLevyProbabilityMeasure d hd
                  (FinitePDMP.applyMark
                    (FinitePDMP.timedCandidateRecordMark
                      (path (n + 1))) flowed))
                (empiricalAgeLevyProbabilityMeasure d hd flowed) +
              dist
                (empiricalAgeLevyProbabilityMeasure d hd flowed)
                (empiricalAgeLevyProbabilityMeasure d hd current) :=
            dist_triangle _ _ _
          _ ≤ (K : ℝ) / d + gap := by
            exact add_le_add
              (by simpa [dist_comm] using hmark)
              (by simpa [dist_comm] using hflow)
          _ = gap + (K : ℝ) / d := add_comm _ _
      calc
        dist
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (n + 1)).1)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path 0).1) ≤
          dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path (n + 1)).1)
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path n).1) +
            dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path n).1)
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path 0).1) :=
          dist_triangle _ _ _
        _ ≤
            (gap + (K : ℝ) / d) +
              (((FinitePDMP.markedPostSkeleton path n).2 -
                  (FinitePDMP.markedPostSkeleton path 0).2) +
                ((K : ℝ) / d) * n) :=
          add_le_add hstep ih
        _ =
            ((FinitePDMP.markedPostSkeleton path (n + 1)).2 -
                (FinitePDMP.markedPostSkeleton path 0).2) +
              ((K : ℝ) / d) * ((n + 1 : ℕ) : ℝ) := by
          dsimp [gap]
          norm_num [Nat.cast_add, Nat.cast_one]
          ring

/-- Shifted version of the prefix budget, valid between any two proposal
indices. -/
theorem dist_empiricalAgeLevy_markedPostSkeleton_add_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hstrict :
      StrictMono
        (fun n => (FinitePDMP.markedPostSkeleton path n).2))
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (m k : ℕ) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path (m + k)).1)
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path m).1) ≤
      ((FinitePDMP.markedPostSkeleton path (m + k)).2 -
          (FinitePDMP.markedPostSkeleton path m).2) +
        ((K : ℝ) / d) * k := by
  let shifted :
      ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H :=
    fun n => path (m + n)
  have hshiftStrict :
      StrictMono
        (fun n =>
          (FinitePDMP.markedPostSkeleton shifted n).2) := by
    intro first second hfirstSecond
    exact hstrict (Nat.add_lt_add_left hfirstSecond m)
  have hshiftConsistent :
      FinitePDMP.MarkedSkeletonConsistent shifted := by
    intro n
    simpa [shifted, Nat.add_assoc] using
      hconsistent (m + n)
  simpa [shifted] using
    (dist_empiricalAgeLevy_markedPostSkeleton_sub_initial_le
      hd H hcard shifted hshiftStrict hshiftConsistent k)

/-- The prefix budget including the final deterministic aging segment to a
physical observation time. -/
theorem dist_empiricalAgeLevy_markedRealTime_sub_initial_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (n : ℕ) (T : ℝ)
    (hlower : (FinitePDMP.markedPostSkeleton path n).2 ≤ T)
    (hupper :
      T < (FinitePDMP.markedPostSkeleton path (n + 1)).2) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path T))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path 0).1) ≤
      (T - (FinitePDMP.markedPostSkeleton path 0).2) +
        ((K : ℝ) / d) * n := by
  have hprefix :=
    dist_empiricalAgeLevy_markedPostSkeleton_sub_initial_le
      hd H hcard path hregular.1 hconsistent n
  have hflowBase :=
    dist_empiricalAgeLevy_ageFlow_le
      d hd (FinitePDMP.markedPostSkeleton path n).1
        0 (T - (FinitePDMP.markedPostSkeleton path n).2)
  have hflow :
      dist
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path T))
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path n).1) ≤
        T - (FinitePDMP.markedPostSkeleton path n).2 := by
    rw [FinitePDMP.markedRealTimeAge_eq_between
      path hregular.1 n T hlower hupper]
    simpa [FinitePDMP.ageFlow, dist_comm,
      abs_of_nonpos (sub_nonpos.mpr hlower)] using
      (show
        dist
            (empiricalAgeLevyProbabilityMeasure d hd
              (fun i =>
                (FinitePDMP.markedPostSkeleton path n).1 i + 0))
            (empiricalAgeLevyProbabilityMeasure d hd
              (fun i =>
                (FinitePDMP.markedPostSkeleton path n).1 i +
                  (T -
                    (FinitePDMP.markedPostSkeleton path n).2))) ≤
          |0 - (T -
            (FinitePDMP.markedPostSkeleton path n).2)| from
        hflowBase)
  calc
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path T))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path 0).1) ≤
      dist
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path T))
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path n).1) +
        dist
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path n).1)
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path 0).1) :=
      dist_triangle _ _ _
    _ ≤
        (T - (FinitePDMP.markedPostSkeleton path n).2) +
          (((FinitePDMP.markedPostSkeleton path n).2 -
              (FinitePDMP.markedPostSkeleton path 0).2) +
            ((K : ℝ) / d) * n) :=
      add_le_add hflow hprefix
    _ =
        (T - (FinitePDMP.markedPostSkeleton path 0).2) +
          ((K : ℝ) / d) * n := by ring

/-- Arbitrary-window deterministic modulus.  Between physical times `s`
and `t`, the whole empirical law moves by at most elapsed time plus `K/d`
times the number of intervening proposal marks. -/
theorem dist_empiricalAgeLevy_markedRealTime_between_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (m n : ℕ) (s t : ℝ)
    (hms :
      (FinitePDMP.markedPostSkeleton path m).2 ≤ s)
    (hsm :
      s < (FinitePDMP.markedPostSkeleton path (m + 1)).2)
    (hnt :
      (FinitePDMP.markedPostSkeleton path n).2 ≤ t)
    (htn :
      t < (FinitePDMP.markedPostSkeleton path (n + 1)).2)
    (hst : s ≤ t) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path s))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path t)) ≤
      (t - s) + ((K : ℝ) / d) * (n - m) := by
  have hmn : m ≤ n := by
    by_contra hnot
    have hnm : n < m := Nat.lt_of_not_ge hnot
    have htime :
        (FinitePDMP.markedPostSkeleton path (n + 1)).2 ≤
          (FinitePDMP.markedPostSkeleton path m).2 :=
      hregular.1.monotone (Nat.succ_le_iff.mpr hnm)
    exact (not_lt_of_ge (htime.trans (hms.trans hst))) htn
  by_cases heq : m = n
  · subst n
    rw [FinitePDMP.markedRealTimeAge_eq_between
          path hregular.1 m s hms hsm,
      FinitePDMP.markedRealTimeAge_eq_between
          path hregular.1 m t hnt htn]
    have hflow :=
      dist_empiricalAgeLevy_ageFlow_le d hd
        (FinitePDMP.markedPostSkeleton path m).1
        (s - (FinitePDMP.markedPostSkeleton path m).2)
        (t - (FinitePDMP.markedPostSkeleton path m).2)
    simpa [FinitePDMP.ageFlow,
      abs_of_nonpos (sub_nonpos.mpr hst)] using hflow
  · have hmnlt : m < n := lt_of_le_of_ne hmn heq
    let stateS :=
      FinitePDMP.ageFlow
        (FinitePDMP.markedPostSkeleton path m).1
        (s - (FinitePDMP.markedPostSkeleton path m).2)
    let firstGap :=
      (FinitePDMP.markedPostSkeleton path (m + 1)).2 - s
    let firstFlow := FinitePDMP.ageFlow stateS firstGap
    have hfirstGap : 0 < firstGap := by
      dsimp [firstGap]
      linarith
    have hflow :
        dist
            (empiricalAgeLevyProbabilityMeasure d hd stateS)
            (empiricalAgeLevyProbabilityMeasure d hd firstFlow) ≤
          firstGap := by
      have h :=
        dist_empiricalAgeLevy_ageFlow_le
          d hd stateS 0 firstGap
      simpa [firstFlow, FinitePDMP.ageFlow,
        abs_of_neg (neg_lt_zero.mpr hfirstGap)] using h
    have hflowIdentity :
        firstFlow =
          FinitePDMP.ageFlow
            (FinitePDMP.markedPostSkeleton path m).1
            ((FinitePDMP.markedPostSkeleton path (m + 1)).2 -
              (FinitePDMP.markedPostSkeleton path m).2) := by
      funext i
      dsimp [firstFlow, stateS, firstGap, FinitePDMP.ageFlow]
      ring
    have hmark :
        dist
            (empiricalAgeLevyProbabilityMeasure d hd firstFlow)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (m + 1)).1) ≤
          (K : ℝ) / d := by
      rw [hconsistent m, ← hflowIdentity]
      exact dist_empiricalAgeLevy_applyMark_le
        hd H hcard
          (FinitePDMP.timedCandidateRecordMark (path (m + 1)))
          firstFlow
    have hfirst :
        dist
            (empiricalAgeLevyProbabilityMeasure d hd stateS)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (m + 1)).1) ≤
          firstGap + (K : ℝ) / d :=
      (dist_triangle _ _ _).trans (add_le_add hflow hmark)
    let middleCount := n - (m + 1)
    have hindex : m + 1 + middleCount = n := by
      dsimp [middleCount]
      omega
    have hmiddleBase :=
      dist_empiricalAgeLevy_markedPostSkeleton_add_le
        hd H hcard path hregular.1 hconsistent (m + 1) middleCount
    have hmiddle :
        dist
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (m + 1)).1)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path n).1) ≤
          ((FinitePDMP.markedPostSkeleton path n).2 -
              (FinitePDMP.markedPostSkeleton path (m + 1)).2) +
            ((K : ℝ) / d) * middleCount := by
      simpa [hindex, dist_comm] using hmiddleBase
    have hendBase :=
      dist_empiricalAgeLevy_ageFlow_le d hd
        (FinitePDMP.markedPostSkeleton path n).1
        0 (t - (FinitePDMP.markedPostSkeleton path n).2)
    have hend :
        dist
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path n).1)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedRealTimeAge path t)) ≤
          t - (FinitePDMP.markedPostSkeleton path n).2 := by
      rw [FinitePDMP.markedRealTimeAge_eq_between
        path hregular.1 n t hnt htn]
      simpa [FinitePDMP.ageFlow,
        abs_of_nonpos (sub_nonpos.mpr hnt)] using hendBase
    rw [FinitePDMP.markedRealTimeAge_eq_between
      path hregular.1 m s hms hsm]
    change
      dist
          (empiricalAgeLevyProbabilityMeasure d hd stateS)
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path t)) ≤ _
    calc
      dist
          (empiricalAgeLevyProbabilityMeasure d hd stateS)
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path t)) ≤
        dist
            (empiricalAgeLevyProbabilityMeasure d hd stateS)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (m + 1)).1) +
          dist
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedPostSkeleton path (m + 1)).1)
            (empiricalAgeLevyProbabilityMeasure d hd
              (FinitePDMP.markedRealTimeAge path t)) :=
        dist_triangle _ _ _
      _ ≤
          (firstGap + (K : ℝ) / d) +
            (dist
                (empiricalAgeLevyProbabilityMeasure d hd
                  (FinitePDMP.markedPostSkeleton path (m + 1)).1)
                (empiricalAgeLevyProbabilityMeasure d hd
                  (FinitePDMP.markedPostSkeleton path n).1) +
              dist
                (empiricalAgeLevyProbabilityMeasure d hd
                  (FinitePDMP.markedPostSkeleton path n).1)
                (empiricalAgeLevyProbabilityMeasure d hd
                  (FinitePDMP.markedRealTimeAge path t))) := by
        gcongr
        exact dist_triangle _ _ _
      _ ≤
          (firstGap + (K : ℝ) / d) +
            ((((FinitePDMP.markedPostSkeleton path n).2 -
                (FinitePDMP.markedPostSkeleton path (m + 1)).2) +
              ((K : ℝ) / d) * middleCount) +
            (t - (FinitePDMP.markedPostSkeleton path n).2)) :=
        add_le_add le_rfl (add_le_add hmiddle hend)
      _ = (t - s) + ((K : ℝ) / d) * (n - m) := by
        have hcount :
            n - m = middleCount + 1 := by
          dsimp [middleCount]
          omega
        have hcountReal :
            (n : ℝ) - (m : ℝ) =
              (middleCount : ℝ) + 1 := by
          calc
            (n : ℝ) - (m : ℝ) =
                ((n - m : ℕ) : ℝ) := by
              rw [Nat.cast_sub hmn]
            _ = ((middleCount + 1 : ℕ) : ℝ) := by
              rw [hcount]
            _ = (middleCount : ℝ) + 1 := by
              norm_num
        rw [hcountReal]
        dsimp [firstGap]
        ring

/-- Count-process form of the arbitrary-window modulus.  This eliminates
the auxiliary interval indices and exposes exactly the Poisson candidate
increment required by exponential tightness. -/
theorem dist_empiricalAgeLevy_markedRealTime_between_count_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path s))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path t)) ≤
      (t - s) +
        ((K : ℝ) / d) *
          (FinitePDMP.boundedUniformizedMarkedRecordCountAt t path -
            FinitePDMP.boundedUniformizedMarkedRecordCountAt s path) := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨m, hms, hsm⟩ :=
    hregular.exists_interval hs
  obtain ⟨n, hnt, htn⟩ :=
    hregular.exists_interval ht
  have hcountS :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt s path = m := by
    calc
      FinitePDMP.boundedUniformizedMarkedRecordCountAt s path =
          FinitePDMP.lastTimedCandidateIndex
            (FinitePDMP.markedPostSkeleton path) s :=
        FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
          s path hregular.2.1 hregular.1 m hms hsm
      _ = m :=
        FinitePDMP.lastTimedCandidateIndex_eq
          (FinitePDMP.markedPostSkeleton path)
          hregular.1 m s hms hsm
  have hcountT :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt t path = n := by
    calc
      FinitePDMP.boundedUniformizedMarkedRecordCountAt t path =
          FinitePDMP.lastTimedCandidateIndex
            (FinitePDMP.markedPostSkeleton path) t :=
        FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
          t path hregular.2.1 hregular.1 n hnt htn
      _ = n :=
        FinitePDMP.lastTimedCandidateIndex_eq
          (FinitePDMP.markedPostSkeleton path)
          hregular.1 n t hnt htn
  simpa [hcountS, hcountT] using
    (dist_empiricalAgeLevy_markedRealTime_between_le
      hd H hcard path hregular hconsistent
        m n s t hms hsm hnt htn hst)

/-- A deterministic all-window modulus criterion.  If the total number of
proposals before `T` is at most `M` and no block of `N` consecutive
inter-candidate gaps among the first `M+1` starting positions fits inside a
window of length `δ`, then every physical-time window of length `δ` moves
the empirical law by at most `δ + (K/d)N`. -/
theorem dist_empiricalAgeLevy_all_windows_le
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (T δ : ℝ) (M N : ℕ)
    (hcount :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt T path ≤ M)
    (hblocks :
      ∀ q : ℕ, q ≤ M + 1 →
        δ <
          (FinitePDMP.markedPostSkeleton path (q + N)).2 -
            (FinitePDMP.markedPostSkeleton path q).2) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ δ →
      dist
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path s))
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path t)) ≤
        δ + ((K : ℝ) / d) * N := by
  intro s t hs hst htT hwindow
  obtain ⟨m, hms, hsm⟩ :=
    hregular.exists_interval hs
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨n, hnt, htn⟩ :=
    hregular.exists_interval ht
  have hcountS :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt s path = m := by
    calc
      FinitePDMP.boundedUniformizedMarkedRecordCountAt s path =
          FinitePDMP.lastTimedCandidateIndex
            (FinitePDMP.markedPostSkeleton path) s :=
        FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
          s path hregular.2.1 hregular.1 m hms hsm
      _ = m :=
        FinitePDMP.lastTimedCandidateIndex_eq
          (FinitePDMP.markedPostSkeleton path)
          hregular.1 m s hms hsm
  have hcountT :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt t path = n := by
    calc
      FinitePDMP.boundedUniformizedMarkedRecordCountAt t path =
          FinitePDMP.lastTimedCandidateIndex
            (FinitePDMP.markedPostSkeleton path) t :=
        FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
          t path hregular.2.1 hregular.1 n hnt htn
      _ = n :=
        FinitePDMP.lastTimedCandidateIndex_eq
          (FinitePDMP.markedPostSkeleton path)
          hregular.1 n t hnt htn
  have hcountHorizon :
      FinitePDMP.boundedUniformizedMarkedRecordCountAt t path ≤
        FinitePDMP.boundedUniformizedMarkedRecordCountAt T path := by
    have hTnonneg : 0 ≤ T := ht.trans htT
    obtain ⟨j, hjT, hTj⟩ :=
      hregular.exists_interval hTnonneg
    have hjCount :
        FinitePDMP.boundedUniformizedMarkedRecordCountAt T path = j := by
      calc
        FinitePDMP.boundedUniformizedMarkedRecordCountAt T path =
            FinitePDMP.lastTimedCandidateIndex
              (FinitePDMP.markedPostSkeleton path) T :=
          FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
            T path hregular.2.1 hregular.1 j hjT hTj
        _ = j :=
          FinitePDMP.lastTimedCandidateIndex_eq
            (FinitePDMP.markedPostSkeleton path)
            hregular.1 j T hjT hTj
    rw [hcountT, hjCount]
    by_contra hnot
    have hjn : j < n := Nat.lt_of_not_ge hnot
    have htime :
        (FinitePDMP.markedPostSkeleton path (j + 1)).2 ≤
          (FinitePDMP.markedPostSkeleton path n).2 :=
      hregular.1.monotone (Nat.succ_le_iff.mpr hjn)
    exact (not_lt_of_ge (htime.trans (hnt.trans htT))) hTj
  have hnM : n ≤ M := by
    rw [← hcountT]
    exact hcountHorizon.trans hcount
  have hmn : m ≤ n := by
    by_contra hnot
    have hnm : n < m := Nat.lt_of_not_ge hnot
    have htime :
        (FinitePDMP.markedPostSkeleton path (n + 1)).2 ≤
          (FinitePDMP.markedPostSkeleton path m).2 :=
      hregular.1.monotone (Nat.succ_le_iff.mpr hnm)
    exact (not_lt_of_ge (htime.trans (hms.trans hst))) htn
  have hdiff : n - m ≤ N := by
    by_contra hnot
    have hNdiff : N < n - m := Nat.lt_of_not_ge hnot
    let q := m + 1
    have hqM : q ≤ M + 1 := by
      dsimp [q]
      omega
    have hqNn : q + N ≤ n := by
      dsimp [q]
      omega
    have htimeUpper :
        (FinitePDMP.markedPostSkeleton path (q + N)).2 ≤ t :=
      (hregular.1.monotone hqNn).trans hnt
    have htimeLower :
        s < (FinitePDMP.markedPostSkeleton path q).2 := by
      simpa [q] using hsm
    have hshort :
        (FinitePDMP.markedPostSkeleton path (q + N)).2 -
            (FinitePDMP.markedPostSkeleton path q).2 <
          t - s := by
      linarith
    exact (not_lt_of_ge
      (hshort.le.trans hwindow)) (hblocks q hqM)
  have hpath :=
    dist_empiricalAgeLevy_markedRealTime_between_le
      hd H hcard path hregular hconsistent
        m n s t hms hsm hnt htn hst
  exact hpath.trans (add_le_add hwindow
    (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hdiff)
      (by positivity)))

/-- If proposal `N` occurs after `T`, the real-time empirical law has paid
at most `N` hyperedge jumps before `T`. -/
theorem dist_empiricalAgeLevy_markedRealTime_le_of_time_lt
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (N : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hNth : T < (FinitePDMP.markedPostSkeleton path N).2) :
    dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path T))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path 0).1) ≤
      T + ((K : ℝ) / d) * N := by
  obtain ⟨n, hlower, hupper⟩ :=
    hregular.exists_interval hT
  have hnN : n < N := by
    by_contra hnot
    have hNn : N ≤ n := Nat.le_of_not_gt hnot
    have htime :
        (FinitePDMP.markedPostSkeleton path N).2 ≤
          (FinitePDMP.markedPostSkeleton path n).2 :=
      hregular.1.monotone hNn
    exact (not_lt_of_ge (htime.trans hlower)) hNth
  have hpath :=
    dist_empiricalAgeLevy_markedRealTime_sub_initial_le
      hd H hcard path hregular hconsistent n T hlower hupper
  rw [hregular.2.1, sub_zero] at hpath
  have hncast : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hnN.le
  have hcoefficient : 0 ≤ (K : ℝ) / d := by
    positivity
  exact hpath.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hncast hcoefficient))

/-- End-to-end exponential bound in the explicit weak metric.  This
upgrades the earlier scalar-cylinder estimate: one clock tail controls the
entire empirical probability measure in Lévy--Prokhorov distance. -/
theorem boundedUniformized_empiricalAgeLevy_modulus_exp
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal :
      FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ)
    (ε θ T : ℝ) (N : ℕ)
    (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hbudget : T + ((K : ℝ) / d) * N ≤ ε) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    μ.real
        {path |
          ε <
            dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedRealTimeAge path T))
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedPostSkeleton path 0).1)} ≤
      Real.exp
        (θ * T -
          (N : ℝ) * Real.log (1 + θ / Λ)) := by
  dsimp only
  let μ :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  let bad :
      Set
        (ℕ →
          FinitePDMP.TimedCandidateRecord (Fin d) H) :=
    {path |
      ε <
        dist
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path T))
          (empiricalAgeLevyProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path 0).1)}
  let excessive :
      Set
        (ℕ →
          FinitePDMP.TimedCandidateRecord (Fin d) H) :=
    {path |
      (FinitePDMP.markedPostSkeleton path N).2 ≤ T}
  have hregular :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedPathRegular path :=
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hconsistent :
      ∀ᵐ path ∂μ,
        FinitePDMP.MarkedSkeletonConsistent path := by
    simpa [FinitePDMP.MarkedSkeletonConsistent] using
      (FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_consistent
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial)
  have hae : bad ≤ᵐ[μ] excessive := by
    filter_upwards [hregular, hconsistent]
      with path hpath hpathConsistent
    intro hbad
    change ε <
      dist
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path T))
        (empiricalAgeLevyProbabilityMeasure d hd
          (FinitePDMP.markedPostSkeleton path 0).1) at hbad
    change
      (FinitePDMP.markedPostSkeleton path N).2 ≤ T
    by_contra hnot
    have hNth :
        T < (FinitePDMP.markedPostSkeleton path N).2 :=
      lt_of_not_ge hnot
    have hbound :=
      dist_empiricalAgeLevy_markedRealTime_le_of_time_lt
        hd H hcard path hpath hpathConsistent N T hT hNth
    linarith
  have hmeasure : μ bad ≤ μ excessive :=
    measure_mono_ae hae
  have hreal : μ.real bad ≤ μ.real excessive :=
    ENNReal.toReal_mono (measure_ne_top μ excessive) hmeasure
  exact hreal.trans
    (FinitePDMP.boundedUniformizedMarkedRecordTrajectory_time_lower_tail_exp
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial θ T hθ N)

/-- Uniform short-window exponential modulus for the whole empirical-age
trajectory.  The first term controls the total number of proposals before
`T`; the second controls every block of `N` consecutive proposal clocks
whose starting index can occur before that horizon. -/
theorem boundedUniformized_empiricalAgeLevy_all_windows_exp
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (Mbound Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ Mbound)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal :
      FinitePDMP.totalIntensityBound H coefficient Mbound ≤ Λ)
    (initial : Fin d → ℝ)
    (θ T δ : ℝ) (M N : ℕ)
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    μ.real
        {path |
          ∃ s t : ℝ,
            0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧
              δ + ((K : ℝ) / d) * N <
                dist
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path s))
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path t))} ≤
      Real.exp
          (θ * T -
            ((M + 1 : ℕ) : ℝ) * Real.log (1 + θ / Λ)) +
        ((M + 2 : ℕ) : ℝ) *
          Real.exp
            (θ * δ -
              (N : ℝ) * Real.log (1 + θ / Λ)) := by
  dsimp only
  let μ :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  let bad :
      Set
        (ℕ →
          FinitePDMP.TimedCandidateRecord (Fin d) H) :=
    {path |
      ∃ s t : ℝ,
        0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧
          δ + ((K : ℝ) / d) * N <
            dist
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedRealTimeAge path s))
              (empiricalAgeLevyProbabilityMeasure d hd
                (FinitePDMP.markedRealTimeAge path t))}
  let excessive :
      Set
        (ℕ →
          FinitePDMP.TimedCandidateRecord (Fin d) H) :=
    {path |
      (FinitePDMP.markedPostSkeleton path (M + 1)).2 ≤ T}
  let dense :
      Set
        (ℕ →
          FinitePDMP.TimedCandidateRecord (Fin d) H) :=
    ⋃ q : Fin (M + 2),
      {path |
        (FinitePDMP.markedPostSkeleton path (q + N)).2 -
            (FinitePDMP.markedPostSkeleton path q).2 ≤ δ}
  have hregular :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedPathRegular path :=
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hconsistent :
      ∀ᵐ path ∂μ,
        FinitePDMP.MarkedSkeletonConsistent path := by
    simpa [FinitePDMP.MarkedSkeletonConsistent] using
      (FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_consistent
        H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial)
  have hae :
      ∀ᵐ path ∂μ, path ∈ bad → path ∈ excessive ∪ dense := by
    filter_upwards [hregular, hconsistent]
      with path hpath hpathConsistent
    intro hbad
    by_cases hexcessive : path ∈ excessive
    · exact Set.mem_union_left dense hexcessive
    by_cases hdense : path ∈ dense
    · exact Set.mem_union_right excessive hdense
    exfalso
    have hcount :
        FinitePDMP.boundedUniformizedMarkedRecordCountAt T path ≤ M := by
      obtain ⟨j, hjT, hTj⟩ := hpath.exists_interval hT
      have hjCount :
          FinitePDMP.boundedUniformizedMarkedRecordCountAt T path = j := by
        calc
          FinitePDMP.boundedUniformizedMarkedRecordCountAt T path =
              FinitePDMP.lastTimedCandidateIndex
                (FinitePDMP.markedPostSkeleton path) T :=
            FinitePDMP.boundedUniformizedMarkedRecordCountAt_eq_lastTimedCandidateIndex
              T path hpath.2.1 hpath.1 j hjT hTj
          _ = j :=
            FinitePDMP.lastTimedCandidateIndex_eq
              (FinitePDMP.markedPostSkeleton path)
              hpath.1 j T hjT hTj
      rw [hjCount]
      by_contra hnot
      have hMj : M + 1 ≤ j := by omega
      have htime :
          (FinitePDMP.markedPostSkeleton path (M + 1)).2 ≤
            (FinitePDMP.markedPostSkeleton path j).2 :=
        hpath.1.monotone hMj
      apply hexcessive
      change
        (FinitePDMP.markedPostSkeleton path (M + 1)).2 ≤ T
      exact htime.trans hjT
    have hblocks :
        ∀ q : ℕ, q ≤ M + 1 →
          δ <
            (FinitePDMP.markedPostSkeleton path (q + N)).2 -
              (FinitePDMP.markedPostSkeleton path q).2 := by
      intro q hq
      have hqfin : q < M + 2 := by omega
      have hnotblock :
          ¬
            (FinitePDMP.markedPostSkeleton path (q + N)).2 -
                (FinitePDMP.markedPostSkeleton path q).2 ≤ δ := by
        intro hblock
        apply hdense
        refine Set.mem_iUnion.2 ⟨⟨q, hqfin⟩, ?_⟩
        exact hblock
      exact lt_of_not_ge hnotblock
    obtain ⟨s, t, hs, hst, htT, hwindow, hfar⟩ := hbad
    exact (not_lt_of_ge
      (dist_empiricalAgeLevy_all_windows_le
        hd H hcard path hpath hpathConsistent
          T δ M N hcount hblocks s t hs hst htT hwindow)) hfar
  have hmeasure :
      μ bad ≤ μ (excessive ∪ dense) :=
    measure_mono_ae hae
  have hreal :
      μ.real bad ≤ μ.real (excessive ∪ dense) :=
    ENNReal.toReal_mono
      (measure_ne_top μ (excessive ∪ dense)) hmeasure
  calc
    μ.real bad ≤ μ.real (excessive ∪ dense) := hreal
    _ ≤ μ.real excessive + μ.real dense :=
      measureReal_union_le excessive dense
    _ ≤
        Real.exp
            (θ * T -
              ((M + 1 : ℕ) : ℝ) * Real.log (1 + θ / Λ)) +
          ((M + 2 : ℕ) : ℝ) *
            Real.exp
              (θ * δ -
                (N : ℝ) * Real.log (1 + θ / Λ)) := by
      apply add_le_add
      · exact
          FinitePDMP.boundedUniformizedMarkedRecordTrajectory_time_lower_tail_exp
            H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
              hhazardMeasurable hglobal initial θ T hθ (M + 1)
      · simpa [dense, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (FinitePDMP.boundedUniformizedMarkedRecordTrajectory_shifted_block_union_exp
            H coefficient hazard Mbound Λ hΛ hcoefficient hhazard
              hhazardMeasurable hglobal initial θ δ hθ (M + 1) N)

/-- Speed-`d` form of the uniform short-window estimate when the dominating
proposal intensity is `λ d`.  Choosing the Chernoff parameter as `η d`
makes both exponential costs visibly proportional to the particle number;
the only prefactor is the finite number `M+2` of possible clock blocks. -/
theorem boundedUniformized_empiricalAgeLevy_all_windows_speed_d
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (Mbound rate : ℝ) (hrate : 0 < rate)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ Mbound)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal :
      FinitePDMP.totalIntensityBound H coefficient Mbound ≤ rate * d)
    (initial : Fin d → ℝ)
    (η T δ : ℝ) (M N : ℕ)
    (hT : 0 ≤ T) (hη : 0 ≤ η) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard Mbound (rate * d)
          (mul_pos hrate (by exact_mod_cast hd))
          hcoefficient hhazard hhazardMeasurable hglobal initial
    μ.real
        {path |
          ∃ s t : ℝ,
            0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧
              δ + ((K : ℝ) / d) * N <
                dist
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path s))
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path t))} ≤
      Real.exp
          ((d : ℝ) * (η * T) -
            ((M + 1 : ℕ) : ℝ) * Real.log (1 + η / rate)) +
        ((M + 2 : ℕ) : ℝ) *
          Real.exp
            ((d : ℝ) * (η * δ) -
              (N : ℝ) * Real.log (1 + η / rate)) := by
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hΛ : 0 < rate * (d : ℝ) := mul_pos hrate hdreal
  have hθ : 0 ≤ η * (d : ℝ) := mul_nonneg hη hdreal.le
  have hratio :
      η * (d : ℝ) / (rate * (d : ℝ)) = η / rate := by
    field_simp [hdreal.ne', hrate.ne']
  simpa only [hratio, mul_assoc, mul_left_comm, mul_comm] using
    (boundedUniformized_empiricalAgeLevy_all_windows_exp
      hd H hcard coefficient hazard Mbound (rate * d) hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial
        (η * d) T δ M N hT hθ)

/-- Manuscript-style exponential-modulus criterion.  Once the count and
shifted-block Chernoff exponents are each at most `-d R` (with the logarithm
of the finite block prefactor included in the second inequality), the
probability of any bad short window is at most `2 exp (-d R)`. -/
theorem boundedUniformized_empiricalAgeLevy_all_windows_two_exp
    {d K : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (hcard : ∀ edge : ↥H, (edge : Hyperedge (Fin d)).card ≤ K)
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (Mbound rate : ℝ) (hrate : 0 < rate)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ Mbound)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal :
      FinitePDMP.totalIntensityBound H coefficient Mbound ≤ rate * d)
    (initial : Fin d → ℝ)
    (η T δ R : ℝ) (M N : ℕ)
    (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hcountExponent :
      (d : ℝ) * (η * T) -
          ((M + 1 : ℕ) : ℝ) * Real.log (1 + η / rate) ≤
        -(d : ℝ) * R)
    (hblockExponent :
      Real.log ((M + 2 : ℕ) : ℝ) +
          ((d : ℝ) * (η * δ) -
            (N : ℝ) * Real.log (1 + η / rate)) ≤
        -(d : ℝ) * R) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard Mbound (rate * d)
          (mul_pos hrate (by exact_mod_cast hd))
          hcoefficient hhazard hhazardMeasurable hglobal initial
    μ.real
        {path |
          ∃ s t : ℝ,
            0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧
              δ + ((K : ℝ) / d) * N <
                dist
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path s))
                  (empiricalAgeLevyProbabilityMeasure d hd
                    (FinitePDMP.markedRealTimeAge path t))} ≤
      2 * Real.exp (-(d : ℝ) * R) := by
  have hbase :=
    boundedUniformized_empiricalAgeLevy_all_windows_speed_d
      hd H hcard coefficient hazard Mbound rate hrate
        hcoefficient hhazard hhazardMeasurable hglobal initial
        η T δ M N hT hη
  have hcount :
      Real.exp
          ((d : ℝ) * (η * T) -
            ((M + 1 : ℕ) : ℝ) * Real.log (1 + η / rate)) ≤
        Real.exp (-(d : ℝ) * R) :=
    Real.exp_le_exp.mpr hcountExponent
  have hMpositive : (0 : ℝ) < (M + 2 : ℕ) := by positivity
  have hblock :
      ((M + 2 : ℕ) : ℝ) *
          Real.exp
            ((d : ℝ) * (η * δ) -
              (N : ℝ) * Real.log (1 + η / rate)) ≤
        Real.exp (-(d : ℝ) * R) := by
    calc
      ((M + 2 : ℕ) : ℝ) *
          Real.exp
            ((d : ℝ) * (η * δ) -
              (N : ℝ) * Real.log (1 + η / rate)) =
        Real.exp
          (Real.log ((M + 2 : ℕ) : ℝ) +
            ((d : ℝ) * (η * δ) -
              (N : ℝ) * Real.log (1 + η / rate))) := by
          rw [Real.exp_add, Real.exp_log hMpositive]
      _ ≤ Real.exp (-(d : ℝ) * R) :=
        Real.exp_le_exp.mpr hblockExponent
  exact hbase.trans ((add_le_add hcount hblock).trans_eq (by ring))

end Renewal.EmpiricalAgeMeasurePath
