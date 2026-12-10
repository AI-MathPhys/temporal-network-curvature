import Renewal.FinitePDMPPathTightness
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Empirical age probability measures

The path estimates are initially expressed through finite empirical
cylinders.  This module packages every age vector as a genuine probability
measure and identifies integration against that measure with the cylinder.
It is the bridge from the finite PDMP estimates to Mathlib's weak topology
and Prokhorov machinery.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Renewal.EmpiricalAgeMeasurePath

/-- Probability measures supported by one fixed compact set form a compact
set in Mathlib's weak topology. -/
theorem isCompact_probabilityMeasures_supportedOn
    {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {μ : ProbabilityMeasure ℝ | μ Kᶜ = 0} := by
  have h :=
    isCompact_setOf_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => 0)
      (K := fun _ : ℕ => K)
      tendsto_const_nhds (fun _ => hK) (Or.inl inferInstance)
  simpa using h

/-- The empirical probability measure of a nonempty finite age vector. -/
noncomputable def empiricalAgeProbabilityMeasure
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ) :
    ProbabilityMeasure ℝ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let p : ProbabilityMeasure (Fin d) :=
    ⟨(PMF.uniformOfFintype (Fin d)).toMeasure, inferInstance⟩
  exact p.map (measurable_of_finite ages).aemeasurable

/-- Integration of a continuous test function against the empirical
probability measure is exactly the finite empirical cylinder. -/
theorem integral_empiricalAgeProbabilityMeasure_eq_cylinder
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ age, f age ∂(empiricalAgeProbabilityMeasure d hd ages : Measure ℝ) =
      Renewal.AgeHamiltonian.cylinder d f ages := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  change
    ∫ age, f age ∂
        (((PMF.uniformOfFintype (Fin d)).toMeasure).map ages) =
      Renewal.AgeHamiltonian.cylinder d f ages
  rw [MeasureTheory.integral_map
    (measurable_of_finite ages).aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply]
  unfold Renewal.AgeHamiltonian.cylinder
    Renewal.AgeHamiltonian.empiricalAverage
  have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp [hdreal]

/-- The empirical-measure map from a finite age vector to the weak topology
on probability measures is continuous. -/
theorem continuous_empiricalAgeProbabilityMeasure
    (d : ℕ) (hd : 0 < d) :
    Continuous (empiricalAgeProbabilityMeasure d hd :
      (Fin d → ℝ) → ProbabilityMeasure ℝ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have heq :
      (fun ages : Fin d → ℝ =>
        ∫ age, f age ∂
          (empiricalAgeProbabilityMeasure d hd ages : Measure ℝ)) =
      fun ages => Renewal.AgeHamiltonian.cylinder d f ages := by
    funext ages
    exact integral_empiricalAgeProbabilityMeasure_eq_cylinder
      d hd ages f f.continuous
  rw [heq]
  unfold Renewal.AgeHamiltonian.cylinder
    Renewal.AgeHamiltonian.empiricalAverage
  fun_prop

/-- The same empirical-measure map is measurable for Mathlib's Giry
sigma-algebra on probability measures.  This is proved directly rather than
deduced from weak continuity, since Mathlib intentionally keeps the Giry and
Borel structures distinct at this level of generality. -/
theorem measurable_empiricalAgeProbabilityMeasure
    (d : ℕ) (hd : 0 < d) :
    Measurable (empiricalAgeProbabilityMeasure d hd :
      (Fin d → ℝ) → ProbabilityMeasure ℝ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun ages : Fin d → ℝ =>
    (((PMF.uniformOfFintype (Fin d)).toMeasure).map ages) s)
  simp_rw [Measure.map_apply (measurable_of_finite _) hs,
    PMF.toMeasure_apply_fintype]
  apply Finset.measurable_fun_sum
  intro i hi
  exact measurable_const.indicator ((measurable_pi_apply i) hs)

/-- A regular marked finite-PDMP trajectory induces a right-continuous path
in the weak topology of empirical age probability measures. -/
noncomputable def empiricalAgeMeasureRightContinuousPath
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) :
    Renewal.RightContinuousPath (ProbabilityMeasure ℝ) := by
  refine ⟨fun t =>
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t), ?_⟩
  intro t
  exact (continuous_empiricalAgeProbabilityMeasure d hd).continuousAt
    |>.comp_continuousWithinAt
      (FinitePDMP.continuousWithinAt_markedRealTimeAge_Ici
        path hregular t)

@[simp] theorem empiricalAgeMeasureRightContinuousPath_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) (t : ℝ) :
    (empiricalAgeMeasureRightContinuousPath hd path hregular).1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t) := rfl

/-- The empirical age-measure trajectory of every regular finite record is
càdlàg in Mathlib's weak probability-measure topology. -/
noncomputable def empiricalAgeMeasureCadlagPath
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) :
    Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ) := by
  refine ⟨empiricalAgeMeasureRightContinuousPath hd path hregular, ?_⟩
  intro t ht
  obtain ⟨left, hleft⟩ :=
    FinitePDMP.exists_tendsto_markedRealTimeAge_left
      path hregular ht
  refine ⟨empiricalAgeProbabilityMeasure d hd left, ?_⟩
  exact (continuous_empiricalAgeProbabilityMeasure d hd).continuousAt.tendsto.comp
    hleft

@[simp] theorem empiricalAgeMeasureCadlagPath_apply
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) (t : ℝ) :
    (empiricalAgeMeasureCadlagPath hd path hregular).1.1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t) := rfl

/-- Continuous pointwise pushforward from right-continuous finite age-vector
paths to right-continuous empirical probability-measure paths. -/
noncomputable def empiricalAgeMeasurePathMap
    {d : ℕ} (hd : 0 < d)
    (agePath : Renewal.RightContinuousPath (Fin d → ℝ)) :
    Renewal.RightContinuousPath (ProbabilityMeasure ℝ) := by
  refine ⟨fun t => empiricalAgeProbabilityMeasure d hd (agePath.1 t), ?_⟩
  intro t
  exact (continuous_empiricalAgeProbabilityMeasure d hd).continuousAt
    |>.comp_continuousWithinAt (agePath.2 t)

@[simp] theorem empiricalAgeMeasurePathMap_apply
    {d : ℕ} (hd : 0 < d)
    (agePath : Renewal.RightContinuousPath (Fin d → ℝ)) (t : ℝ) :
    (empiricalAgeMeasurePathMap hd agePath).1 t =
      empiricalAgeProbabilityMeasure d hd (agePath.1 t) := rfl

theorem measurable_empiricalAgeMeasurePathMap
    {d : ℕ} (hd : 0 < d) :
    Measurable (empiricalAgeMeasurePathMap hd) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.2
  intro t
  exact (measurable_empiricalAgeProbabilityMeasure d hd).comp
    ((measurable_pi_apply t).comp measurable_subtype_coe)

/-- Pointwise empirical-measure pushforward on nonnegative-time càdlàg
paths. Continuous weak pushforward preserves every finite left limit. -/
noncomputable def empiricalAgeMeasureCadlagMap
    {d : ℕ} (hd : 0 < d)
    (agePath : Renewal.CadlagOnNonnegativePath (Fin d → ℝ)) :
    Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ) := by
  refine ⟨empiricalAgeMeasurePathMap hd agePath.1, ?_⟩
  intro t ht
  obtain ⟨left, hleft⟩ := agePath.2 t ht
  refine ⟨empiricalAgeProbabilityMeasure d hd left, ?_⟩
  exact (continuous_empiricalAgeProbabilityMeasure d hd).continuousAt.tendsto.comp
    hleft

theorem measurable_empiricalAgeMeasureCadlagMap
    {d : ℕ} (hd : 0 < d) :
    Measurable (empiricalAgeMeasureCadlagMap hd) := by
  apply Measurable.subtype_mk
  exact (measurable_empiricalAgeMeasurePathMap hd).comp
    measurable_subtype_coe

/-- Measurable right-continuous empirical-measure trajectory obtained from
the globally defined right-continuous version of the marked finite PDMP. -/
noncomputable def measurableEmpiricalAgeRightContinuousTrajectory
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H) :
    Renewal.RightContinuousPath (ProbabilityMeasure ℝ) :=
  empiricalAgeMeasurePathMap hd
    (FinitePDMP.markedRealTimeAgeRightContinuousVersion path)

/-- Measurable càdlàg weak empirical-measure trajectory of the marked finite
PDMP, with the same null-set modification as the age-vector version. -/
noncomputable def measurableEmpiricalAgeCadlagTrajectory
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H) :
    Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ) :=
  empiricalAgeMeasureCadlagMap hd
    (FinitePDMP.markedRealTimeAgeCadlagVersion path)

theorem measurable_measurableEmpiricalAgeCadlagTrajectory
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    [MeasurableSpace (Option ↑H)] :
    Measurable
      (measurableEmpiricalAgeCadlagTrajectory hd :
        (ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H) →
          Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ)) :=
  (measurable_empiricalAgeMeasureCadlagMap hd).comp
    FinitePDMP.measurable_markedRealTimeAgeCadlagVersion

theorem measurable_measurableEmpiricalAgeRightContinuousTrajectory
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    [MeasurableSpace (Option ↑H)] :
    Measurable
      (measurableEmpiricalAgeRightContinuousTrajectory hd :
        (ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H) →
          Renewal.RightContinuousPath (ProbabilityMeasure ℝ)) :=
  (measurable_empiricalAgeMeasurePathMap hd).comp
    FinitePDMP.measurable_markedRealTimeAgeRightContinuousVersion

/-- On every regular record, the measurable right-continuous version agrees
with the actual empirical measure at every physical time. -/
theorem measurableEmpiricalAgeRightContinuousTrajectory_eq
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path) :
    (measurableEmpiricalAgeRightContinuousTrajectory hd path).1 =
      fun t => empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t) := by
  funext t
  simp only [measurableEmpiricalAgeRightContinuousTrajectory,
    empiricalAgeMeasurePathMap_apply]
  rw [FinitePDMP.markedRealTimeAgeRightContinuousVersion_eq path hregular]

/-- Law of the complete right-continuous empirical age-measure trajectory of
the bounded finite PDMP. -/
noncomputable def boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    Measure (Renewal.RightContinuousPath (ProbabilityMeasure ℝ)) :=
  (FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial).map
    (measurableEmpiricalAgeRightContinuousTrajectory hd)

theorem boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure_isProbability
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure
        hd H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial) := by
  unfold boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure
  letI :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  exact Measure.isProbabilityMeasure_map
    (measurable_measurableEmpiricalAgeRightContinuousTrajectory hd).aemeasurable

/-- Law of the same empirical trajectory on the nonnegative-time càdlàg
path space. -/
noncomputable def boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    Measure (Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ)) :=
  (FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial).map
    (measurableEmpiricalAgeCadlagTrajectory hd)

theorem boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure_isProbability
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure
        hd H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial) := by
  unfold boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure
  letI :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  exact Measure.isProbabilityMeasure_map
    (measurable_measurableEmpiricalAgeCadlagTrajectory hd).aemeasurable

/-- Almost surely, the measurable right-continuous trajectory version is
pointwise the empirical measure of the actual physical-time age vector. -/
theorem ae_boundedUniformized_measurableEmpiricalAgeTrajectory_eq
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    ∀ᵐ path ∂FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial,
      (measurableEmpiricalAgeRightContinuousTrajectory hd path).1 =
        fun t => empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path t) := by
  filter_upwards [
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial] with path hregular
  exact measurableEmpiricalAgeRightContinuousTrajectory_eq
    hd path hregular

theorem ae_boundedUniformized_measurableEmpiricalAgeCadlagTrajectory_eq
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) :
    ∀ᵐ path ∂FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial,
      (measurableEmpiricalAgeCadlagTrajectory hd path).1.1 =
        fun t => empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path t) := by
  filter_upwards [
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial] with path hregular
  funext t
  change empiricalAgeProbabilityMeasure d hd
      ((FinitePDMP.markedRealTimeAgeCadlagVersion path).1.1 t) =
    empiricalAgeProbabilityMeasure d hd
      (FinitePDMP.markedRealTimeAge path t)
  rw [FinitePDMP.markedRealTimeAgeCadlagVersion_eq path hregular]

/-- Every fixed-time marginal of the right-continuous path law is exactly the
law of the empirical measure of the constructed physical-time age vector. -/
theorem boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure_map_eval
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) (t : ℝ) :
    (boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure
        hd H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial).map
      (fun path => path.1 t) =
    (FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial).map
      (fun path => empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t)) := by
  let μ :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have heval : Measurable
      (fun path : Renewal.RightContinuousPath (ProbabilityMeasure ℝ) =>
        path.1 t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have htrajectory :=
    measurable_measurableEmpiricalAgeRightContinuousTrajectory
      (H := H) hd
  rw [boundedUniformizedEmpiricalAgeRightContinuousTrajectoryMeasure,
    Measure.map_map heval htrajectory]
  apply Measure.map_congr
  filter_upwards [
    ae_boundedUniformized_measurableEmpiricalAgeTrajectory_eq
      hd H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial] with path hpath
  change
    (measurableEmpiricalAgeRightContinuousTrajectory hd path).1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t)
  rw [hpath]

theorem boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure_map_eval
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ) (t : ℝ) :
    (boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure
        hd H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial).map
      (fun path => path.1.1 t) =
    (FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial).map
      (fun path => empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t)) := by
  have heval : Measurable
      (fun path :
          Renewal.CadlagOnNonnegativePath (ProbabilityMeasure ℝ) =>
        path.1.1 t) :=
    ((measurable_pi_apply t).comp measurable_subtype_coe).comp
      measurable_subtype_coe
  have htrajectory :=
    measurable_measurableEmpiricalAgeCadlagTrajectory
      (H := H) hd
  rw [boundedUniformizedEmpiricalAgeCadlagTrajectoryMeasure,
    Measure.map_map heval htrajectory]
  apply Measure.map_congr
  filter_upwards [
    ae_boundedUniformized_measurableEmpiricalAgeCadlagTrajectory_eq
      hd H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial] with path hpath
  change
    (measurableEmpiricalAgeCadlagTrajectory hd path).1.1 t =
      empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path t)
  rw [hpath]

/-- If all coordinates lie in a measurable set, the empirical probability
measure gives its complement zero mass. -/
theorem empiricalAgeProbabilityMeasure_compl_eq_zero
    (d : ℕ) (hd : 0 < d) (ages : Fin d → ℝ)
    {K : Set ℝ} (hK : MeasurableSet K)
    (hages : ∀ i, ages i ∈ K) :
    empiricalAgeProbabilityMeasure d hd ages Kᶜ = 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply (ENNReal.toNNReal_eq_zero_iff _).2
  left
  change
    (((PMF.uniformOfFintype (Fin d)).toMeasure).map ages) Kᶜ = 0
  rw [Measure.map_apply (measurable_of_finite ages) hK.compl]
  have hpreimage : ages ⁻¹' Kᶜ = ∅ := by
    ext i
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false]
    exact not_not_intro (hages i)
  rw [hpreimage, measure_empty]

/-- A regular consistent marked path whose initial ages are in `[0,A]`
produces empirical probability measures supported in `[0,A+T]`. -/
theorem empiricalAgeProbabilityMeasure_markedRealTime_supported
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial :
      ∀ u, (FinitePDMP.markedPostSkeleton path 0).1 u ∈ Set.Icc 0 A)
    (T : ℝ) (hT : 0 ≤ T) :
    empiricalAgeProbabilityMeasure d hd
        (FinitePDMP.markedRealTimeAge path T) (Set.Icc 0 (A + T))ᶜ = 0 := by
  apply empiricalAgeProbabilityMeasure_compl_eq_zero
    d hd (FinitePDMP.markedRealTimeAge path T) measurableSet_Icc
  exact FinitePDMP.markedRealTimeAge_mem_Icc path hregular
    hconsistent A hA hinitial T hT

/-- The deterministic support class containing all empirical marginals up to
a fixed horizon is compact in the weak topology. -/
theorem isCompact_empiricalAge_supportClass (A T : ℝ) :
    IsCompact
      {μ : ProbabilityMeasure ℝ | μ (Set.Icc 0 (A + T))ᶜ = 0} :=
  isCompact_probabilityMeasures_supportedOn isCompact_Icc

/-- Under the constructed marked PDMP law, every nonnegative-time empirical
age marginal belongs almost surely to its deterministic compact weak-support
class.  This is genuine compact containment for the state-space component of
the path LDP. -/
theorem ae_boundedUniformized_empiricalAge_supported_all_times
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial : ∀ u, initial u ∈ Set.Icc 0 A) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    ∀ᵐ path ∂μ, ∀ T : ℝ, 0 ≤ T →
      empiricalAgeProbabilityMeasure d hd
          (FinitePDMP.markedRealTimeAge path T)
          (Set.Icc 0 (A + T))ᶜ = 0 := by
  dsimp only
  let μ :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hregular :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedPathRegular path :=
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hconsistent :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedSkeletonConsistent path := by
    simpa [FinitePDMP.MarkedSkeletonConsistent] using
      (FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_consistent
          H coefficient hazard M Λ hΛ hcoefficient hhazard
            hhazardMeasurable hglobal initial)
  have hinitialPath :
      ∀ᵐ path ∂μ,
        ∀ u, (FinitePDMP.markedPostSkeleton path 0).1 u ∈
          Set.Icc 0 A := by
    filter_upwards [
      FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_initial_post
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial] with path hpath
    intro u
    rw [hpath]
    exact hinitial u
  filter_upwards [hregular, hconsistent, hinitialPath]
    with path hpath hpathConsistent hpathInitial
  intro T hT
  exact empiricalAgeProbabilityMeasure_markedRealTime_supported
    hd path hpath hpathConsistent A hA hpathInitial T hT

/-- The empirical probability-measure path on one finite horizon. -/
noncomputable def finiteHorizonEmpiricalAgeMeasurePath
    {d : ℕ} (hd : 0 < d) {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (T : ℝ) :
    Set.Icc (0 : ℝ) T → ProbabilityMeasure ℝ :=
  fun t =>
    empiricalAgeProbabilityMeasure d hd
      (FinitePDMP.markedRealTimeAge path t)

/-- Product-topology path class whose every marginal is supported in the
common compact interval `[0,A+T]`. -/
def finiteHorizonEmpiricalAgeSupportClass
    (A T : ℝ) :
    Set (Set.Icc (0 : ℝ) T → ProbabilityMeasure ℝ) :=
  {γ | ∀ t, γ t (Set.Icc 0 (A + T))ᶜ = 0}

/-- Tychonoff plus Prokhorov: the common-support path class is compact in the
product topology, even before restricting to càdlàg paths. -/
theorem isCompact_finiteHorizonEmpiricalAgeSupportClass
    (A T : ℝ) :
    IsCompact (finiteHorizonEmpiricalAgeSupportClass A T) := by
  unfold finiteHorizonEmpiricalAgeSupportClass
  exact isCompact_pi_infinite fun _ =>
    isCompact_probabilityMeasures_supportedOn isCompact_Icc

/-- Pathwise membership of the actual empirical-measure path in the compact
common-support class. -/
theorem finiteHorizonEmpiricalAgeMeasurePath_mem_supportClass
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (hregular : FinitePDMP.MarkedPathRegular path)
    (hconsistent : FinitePDMP.MarkedSkeletonConsistent path)
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial :
      ∀ u, (FinitePDMP.markedPostSkeleton path 0).1 u ∈ Set.Icc 0 A)
    (T : ℝ) :
    finiteHorizonEmpiricalAgeMeasurePath hd path T ∈
      finiteHorizonEmpiricalAgeSupportClass A T := by
  intro t
  apply empiricalAgeProbabilityMeasure_compl_eq_zero
    d hd (FinitePDMP.markedRealTimeAge path t) measurableSet_Icc
  have hsmall :=
    FinitePDMP.markedRealTimeAge_mem_Icc path hregular hconsistent
      A hA hinitial t t.2.1
  intro u
  constructor
  · exact (hsmall u).1
  · linarith [(hsmall u).2, t.2.2]

/-- Almost-sure compact containment of the complete finite-horizon empirical
measure path in the product topology. -/
theorem ae_boundedUniformized_finiteHorizonEmpiricalAgeMeasurePath_mem_compact
    {d : ℕ} (hd : 0 < d) [DecidableEq (Fin d)]
    (H : Hypergraph (Fin d))
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge (Fin d) → ℝ)
    (hazard : Fin d → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hinitial : ∀ u, initial u ∈ Set.Icc 0 A)
    (T : ℝ) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    ∀ᵐ path ∂μ,
      finiteHorizonEmpiricalAgeMeasurePath hd path T ∈
        finiteHorizonEmpiricalAgeSupportClass A T := by
  dsimp only
  let μ :=
    FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hregular :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedPathRegular path :=
    FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_regular
      H coefficient hazard M Λ hΛ hcoefficient hhazard
        hhazardMeasurable hglobal initial
  have hconsistent :
      ∀ᵐ path ∂μ, FinitePDMP.MarkedSkeletonConsistent path := by
    simpa [FinitePDMP.MarkedSkeletonConsistent] using
      (FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_consistent
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial)
  have hinitialPath :
      ∀ᵐ path ∂μ,
        ∀ u, (FinitePDMP.markedPostSkeleton path 0).1 u ∈
          Set.Icc 0 A := by
    filter_upwards [
      FinitePDMP.ae_boundedUniformizedMarkedRecordTrajectory_initial_post
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial] with path hpath
    intro u
    rw [hpath]
    exact hinitial u
  filter_upwards [hregular, hconsistent, hinitialPath]
    with path hpath hpathConsistent hpathInitial
  exact finiteHorizonEmpiricalAgeMeasurePath_mem_supportClass
    hd path hpath hpathConsistent A hA hpathInitial T

/-- Hence every real-time cylinder estimate proved for the marked finite
PDMP is literally an estimate for weak-test integrals of its empirical
probability-measure path. -/
theorem abs_integral_empiricalAgeProbabilityMeasure_markedRealTime_sub_initial
    {d : ℕ} (hd : 0 < d)
    {H : Hypergraph (Fin d)}
    (path : ℕ → FinitePDMP.TimedCandidateRecord (Fin d) H)
    (T : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    |(∫ age, f age ∂
          (empiricalAgeProbabilityMeasure d hd
            (FinitePDMP.markedRealTimeAge path T) : Measure ℝ)) -
        ∫ age, f age ∂
          (empiricalAgeProbabilityMeasure d hd
            (FinitePDMP.markedPostSkeleton path 0).1 : Measure ℝ)| =
      |AgeHamiltonian.cylinder d f
          (FinitePDMP.markedRealTimeAge path T) -
        AgeHamiltonian.cylinder d f
          (FinitePDMP.markedPostSkeleton path 0).1| := by
  rw [integral_empiricalAgeProbabilityMeasure_eq_cylinder d hd _ f hf,
    integral_empiricalAgeProbabilityMeasure_eq_cylinder d hd _ f hf]

/-- Weak-test form of the constructed finite-PDMP exponential modulus
estimate.  The random path now takes values in genuine empirical probability
measures, and the observable is integration of a continuous bounded
Lipschitz test function. -/
theorem boundedUniformized_empiricalMeasure_test_modulus_exp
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
    (hglobal : FinitePDMP.totalIntensityBound H coefficient M ≤ Λ)
    (initial : Fin d → ℝ)
    (f : ℝ → ℝ) (B L ε θ T : ℝ)
    (hfContinuous : Continuous f)
    (hf : ∀ age, |f age| ≤ B)
    (hLip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (N : ℕ) (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hbudget :
      L * T + (2 * B / d) * K * N ≤ ε) :
    let μ :=
      FinitePDMP.boundedUniformizedMarkedRecordTrajectoryMeasure
        H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial
    μ.real
        {path |
          ε <
            |(∫ age, f age ∂
                (empiricalAgeProbabilityMeasure d hd
                  (FinitePDMP.markedRealTimeAge path T) : Measure ℝ)) -
              ∫ age, f age ∂
                (empiricalAgeProbabilityMeasure d hd
                  (FinitePDMP.markedPostSkeleton path 0).1 :
                    Measure ℝ)|} ≤
      Real.exp (θ * T - (N : ℝ) * Real.log (1 + θ / Λ)) := by
  dsimp only
  simpa only [
    integral_empiricalAgeProbabilityMeasure_eq_cylinder
      d hd _ f hfContinuous] using
    (FinitePDMP.boundedUniformizedMarkedRecordTrajectory_empiricalCylinder_modulus_exp
        hd H hcard coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hglobal initial f B L ε θ T hf hLip N hT hθ
          hbudget)

end Renewal.EmpiricalAgeMeasurePath
