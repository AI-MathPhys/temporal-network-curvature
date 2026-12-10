import Renewal.EmpiricalAgeProkhorov
import Renewal.SkorokhodJ1

/-!
# Empirical age paths in compact-horizon Skorokhod space

This module connects the measurable right-continuous empirical age-measure
trajectory already constructed from the finite PDMP to the genuine
compact-horizon J1 path space.
-/

namespace Renewal.EmpiricalAgeMeasurePath

open MeasureTheory

noncomputable section

/-- A concrete metric inducing Mathlib's weak topology on real probability
measures.  The genuine metric, rather than merely a compatible
pseudo-metric, makes the càdlàg J1 realization separated. -/
noncomputable abbrev weakProbabilityMeasureMetricSpace :
    MetricSpace (ProbabilityMeasure ℝ) :=
  TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure ℝ)

local instance : MetricSpace (ProbabilityMeasure ℝ) :=
  weakProbabilityMeasureMetricSpace

/-- The Lévy--Prokhorov distance between probability measures is globally
bounded by one. -/
theorem edist_levyProbabilityMeasure_le_one
    (first second : LevyProbabilityMeasure) :
    EDist.edist first second ≤ 1 := by
  change levyProkhorovEDist first.toMeasure.toMeasure
      second.toMeasure.toMeasure ≤ 1
  exact
    (levyProkhorovEDist_le_max_measure_univ
      first.toMeasure.toMeasure second.toMeasure.toMeasure).trans_eq (by simp)

/-- Consequently the optimized J1 extended distance is finite on every
Lévy--Prokhorov-valued path, without any separate bounded-range hypothesis. -/
theorem edist_levyCadlagPath_le_one
    {T : ℝ}
    (first second :
      Renewal.SkorokhodJ1.CadlagPathSpace
        T LevyProbabilityMeasure) :
    EDist.edist first second ≤ 1 := by
  change Renewal.SkorokhodJ1.edist first.1.1.toFun second.1.1.toFun ≤ 1
  exact
    (Renewal.SkorokhodJ1.edist_le_uniform
      first.1.1.toFun second.1.1.toFun).trans
      (iSup_le fun t => edist_levyProbabilityMeasure_le_one
        (first.1.1 t) (second.1.1 t))

/-- The empirical-measure J1 space is therefore an ordinary metric space,
not merely an extended metric space.  The induced metric has exactly the
same topology and uniformity as the previously constructed J1 `edist`. -/
noncomputable instance instMetricSpaceLevyCadlagPathSpace
    {T : ℝ} :
    MetricSpace
      (Renewal.SkorokhodJ1.CadlagPathSpace
        T LevyProbabilityMeasure) :=
  EMetricSpace.toMetricSpace fun first second =>
    ne_top_of_le_ne_top (by simp)
      (edist_levyCadlagPath_le_one first second)

/-- Compact weak-support class transported into the explicit
Lévy--Prokhorov metric model. -/
def levyEmpiricalAgeSupportClass (A T : ℝ) :
    Set LevyProbabilityMeasure :=
  LevyProkhorov.probabilityMeasureHomeomorph ''
    {μ : ProbabilityMeasure ℝ |
      μ (Set.Icc 0 (A + T))ᶜ = 0}

/-- The transported common-support class is compact in the concrete
Lévy--Prokhorov metric. -/
theorem isCompact_levyEmpiricalAgeSupportClass (A T : ℝ) :
    IsCompact (levyEmpiricalAgeSupportClass A T) := by
  exact
    (isCompact_empiricalAge_supportClass A T).image
      LevyProkhorov.probabilityMeasureHomeomorph.continuous

/-- The empirical age-measure trajectory of a regular finite marked record,
restricted to `[0,T]` and regarded as a J1 right-continuous path. -/
noncomputable def empiricalAgeMeasureJ1Path
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) :
    Renewal.SkorokhodJ1.RightContinuousPathSpace
      T (ProbabilityMeasure ℝ) :=
  Renewal.SkorokhodJ1.rightContinuousPathToJ1 T
    (empiricalAgeMeasureRightContinuousPath hd path hregular)

@[simp] theorem empiricalAgeMeasureJ1Path_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (empiricalAgeMeasureJ1Path hd path hregular T).1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path (t : ℝ)) := rfl

/-- The J1 path above is exactly the compact-horizon restriction of the
previously constructed measurable càdlàg empirical trajectory. -/
theorem empiricalAgeMeasureJ1Path_eq_restrict_cadlag
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) :
    (empiricalAgeMeasureJ1Path hd path hregular T).1 =
      Renewal.SkorokhodJ1.restrictRightContinuousPath T
        (empiricalAgeMeasureCadlagPath hd path hregular).1 := rfl

/-- The empirical càdlàg trajectory transported to the explicit
Lévy--Prokhorov metric model of weak convergence. -/
noncomputable def empiricalAgeMeasureLevyCadlagPath
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) :
    Renewal.CadlagOnNonnegativePath LevyProbabilityMeasure := by
  let base := empiricalAgeMeasureCadlagPath hd path hregular
  let equivalence :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  refine ⟨⟨fun t => equivalence (base.1.1 t), ?_⟩, ?_⟩
  · intro t
    exact equivalence.continuous.continuousAt.tendsto.comp
      (base.1.2 t)
  · intro t ht
    obtain ⟨left, hleft⟩ := base.2 t ht
    exact ⟨equivalence left,
      equivalence.continuous.continuousAt.tendsto.comp hleft⟩

@[simp] theorem empiricalAgeMeasureLevyCadlagPath_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) (t : ℝ) :
    (empiricalAgeMeasureLevyCadlagPath hd path hregular).1.1 t =
      LevyProkhorov.ofMeasure
        (empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path t)) := rfl

/-- The actual empirical trajectory in the genuine càdlàg J1 space whose
state distance is the explicit Lévy--Prokhorov metric. -/
noncomputable def empiricalAgeMeasureLevyCadlagJ1Path
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) :
    Renewal.SkorokhodJ1.CadlagPathSpace
      T LevyProbabilityMeasure :=
  Renewal.SkorokhodJ1.cadlagOnNonnegativePathToJ1 T
    (empiricalAgeMeasureLevyCadlagPath hd path hregular)

@[simp] theorem empiricalAgeMeasureLevyCadlagJ1Path_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (empiricalAgeMeasureLevyCadlagJ1Path
      hd path hregular T).1.1 t =
      LevyProkhorov.ofMeasure
        (empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path (t : ℝ))) := rfl

/-- Every value of a regular consistent empirical trajectory on `[0,T]`
lies in the same compact Lévy--Prokhorov support class. -/
theorem empiricalAgeMeasureLevyCadlagJ1Path_mem_supportClass
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial :
      ∀ u, (FinitePDMP.markedPostSkeleton path 0).1 u ∈ Set.Icc 0 A)
    (T : ℝ) :
    ∀ t : Set.Icc (0 : ℝ) T,
      (empiricalAgeMeasureLevyCadlagJ1Path hd path hregular T).1.1 t ∈
        levyEmpiricalAgeSupportClass A T := by
  intro t
  refine ⟨empiricalAgeProbabilityMeasure d hd
      (FinitePDMP.markedRealTimeAge path (t : ℝ)), ?_, rfl⟩
  apply empiricalAgeProbabilityMeasure_compl_eq_zero
    d hd (FinitePDMP.markedRealTimeAge path (t : ℝ)) measurableSet_Icc
  intro u
  have hage :=
    FinitePDMP.markedRealTimeAge_mem_Icc path hregular hconsistent
      A hA hinitial (t : ℝ) t.2.1
  exact ⟨(hage u).1,
    (hage u).2.trans (by linarith [t.2.2])⟩

/-- The same empirical trajectory bundled in the genuine càdlàg J1
subspace, including its finite left limits. -/
noncomputable def empiricalAgeMeasureCadlagJ1Path
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) :
    Renewal.SkorokhodJ1.CadlagPathSpace
      T (ProbabilityMeasure ℝ) :=
  Renewal.SkorokhodJ1.cadlagOnNonnegativePathToJ1 T
    (empiricalAgeMeasureCadlagPath hd path hregular)

@[simp] theorem empiricalAgeMeasureCadlagJ1Path_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (empiricalAgeMeasureCadlagJ1Path hd path hregular T).1.1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path (t : ℝ)) := rfl

end

end Renewal.EmpiricalAgeMeasurePath
