import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurable evaluation on right-continuous real paths

Joint evaluation is not measurable on an unrestricted uncountable product
path space.  On right-continuous paths it is the pointwise limit of evaluation
at countably valued upper lattice approximations of time, and is therefore
measurable.  This is the path-space ingredient needed to evaluate processes at
arbitrary real stopping times.
-/

open scoped Topology
open Set Filter MeasureTheory

namespace Renewal

noncomputable section

/-- A measurable choice among countably many measurable branches remains
measurable. -/
theorem measurable_apply_of_countable
    {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Y]
    (index : X → I) (hindex : Measurable index)
    (branch : I → X → Y) (hbranch : ∀ i, Measurable (branch i)) :
    Measurable (fun x => branch (index x) x) := by
  intro s hs
  have hpre : (fun x => branch (index x) x) ⁻¹' s =
      ⋃ i : I, index ⁻¹' {i} ∩ (branch i) ⁻¹' s := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.2 ⟨index x, rfl, hx⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion.1 hx
      change index x = i at hi
      change branch i x ∈ s at hxi
      simpa [hi] using hxi
  rw [hpre]
  exact MeasurableSet.iUnion fun i =>
    (hindex (MeasurableSet.singleton i)).inter (hbranch i hs)

/-- Almost-everywhere measurable version of countable branch selection. -/
theorem aemeasurable_apply_of_countable
    {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Y]
    (mu : Measure X) (index : X → I) (hindex : AEMeasurable index mu)
    (branch : I → X → Y) (hbranch : ∀ i, Measurable (branch i)) :
    AEMeasurable (fun x => branch (index x) x) mu := by
  let measurableIndex : X → I := hindex.mk index
  refine ⟨fun x => branch (measurableIndex x) x,
    measurable_apply_of_countable measurableIndex hindex.measurable_mk branch hbranch,
    ?_⟩
  filter_upwards [hindex.ae_eq_mk] with x hx
  simp [measurableIndex, hx]

/-- Paths with values in an arbitrary topological space that are continuous
from the right at every real time. -/
abbrev RightContinuousPath (Y : Type*) [TopologicalSpace Y] :=
  {path : ℝ → Y // ∀ t, ContinuousWithinAt path (Set.Ici t) t}

/-- Real-valued specialization of `RightContinuousPath`. -/
abbrev RightContinuousRealPath := RightContinuousPath ℝ

/-- Càdlàg paths on physical time `[0,∞)`: right-continuity is encoded on
all of `ℝ`, while a finite left limit is required at every positive time. -/
abbrev CadlagOnNonnegativePath (Y : Type*) [TopologicalSpace Y] :=
  {path : RightContinuousPath Y //
    ∀ t : ℝ, 0 < t →
      ∃ left : Y,
        Tendsto path.1 (nhdsWithin t (Set.Iio t)) (nhds left)}

/-- Upper lattice approximation with mesh `1/(n+1)`. -/
noncomputable def rightTimeGrid (n : ℕ) (t : ℝ) : ℝ :=
  (Int.ceil (((n + 1 : ℕ) : ℝ) * t) : ℝ) / ((n + 1 : ℕ) : ℝ)

theorem measurable_rightTimeGrid (n : ℕ) : Measurable (rightTimeGrid n) := by
  unfold rightTimeGrid
  fun_prop

theorem le_rightTimeGrid (n : ℕ) (t : ℝ) : t ≤ rightTimeGrid n t := by
  have hd : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  apply (le_div_iff₀ hd).2
  simpa [mul_comm] using
    (Int.le_ceil (((n + 1 : ℕ) : ℝ) * t))

theorem rightTimeGrid_lt_add (n : ℕ) (t : ℝ) :
    rightTimeGrid n t < t + 1 / ((n + 1 : ℕ) : ℝ) := by
  have hd : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  apply (div_lt_iff₀ hd).2
  have hc := Int.ceil_lt_add_one (((n + 1 : ℕ) : ℝ) * t)
  convert hc using 1
  field_simp

theorem rightTimeGrid_tendsto (t : ℝ) :
    Tendsto (fun n => rightTimeGrid n t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero
    (f := fun n => dist (rightTimeGrid n t) t)
    (g := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ))
    (fun _ => dist_nonneg)
  · intro n
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_rightTimeGrid n t))]
    exact (sub_le_iff_le_add).2 (by
      simpa [add_comm] using (rightTimeGrid_lt_add n t).le)
  · simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

theorem rightTimeGrid_tendsto_nhdsWithin (t : ℝ) :
    Tendsto (fun n => rightTimeGrid n t) atTop (𝓝[Set.Ici t] t) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨rightTimeGrid_tendsto t,
    Eventually.of_forall fun n => le_rightTimeGrid n t⟩

/-! ## Generic measurable right-continuous path space -/

/-- Evaluation at an upper time-grid point is jointly measurable for
right-continuous paths with values in any measurable space. -/
theorem measurable_rightContinuousPath_eval_grid
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (n : ℕ) :
    Measurable (fun pair : RightContinuousPath Y × ℝ =>
      pair.1.1 (rightTimeGrid n pair.2)) := by
  let index : RightContinuousPath Y × ℝ → ℤ := fun pair =>
    Int.ceil (((n + 1 : ℕ) : ℝ) * pair.2)
  let branch : ℤ → RightContinuousPath Y × ℝ → Y := fun k pair =>
    pair.1.1 ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hindex : Measurable index := by
    dsimp [index]
    fun_prop
  have hbranch : ∀ k, Measurable (branch k) := by
    intro k
    dsimp [branch]
    exact ((measurable_pi_apply
      ((k : ℝ) / ((n + 1 : ℕ) : ℝ))).comp measurable_subtype_coe).comp
        measurable_fst
  simpa [index, branch, rightTimeGrid] using
    measurable_apply_of_countable index hindex branch hbranch

/-- Joint evaluation is measurable on right-continuous paths with values in
an arbitrary pseudo-metrizable Borel space. -/
theorem measurable_rightContinuousPath_eval
    {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (fun pair : RightContinuousPath Y × ℝ =>
      pair.1.1 pair.2) := by
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_rightContinuousPath_eval_grid (Y := Y) n)
  exact tendsto_pi_nhds.2 fun pair =>
    (pair.1.2 pair.2).tendsto.comp
      (rightTimeGrid_tendsto_nhdsWithin pair.2)

/-- Joint evaluation for a Borel space whose topology is merely known to be
pseudo-metrizable.  The auxiliary metric is chosen from that structure and
does not change the topology. -/
theorem measurable_rightContinuousPath_eval_of_pseudoMetrizable
    {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (fun pair : RightContinuousPath Y × ℝ =>
      pair.1.1 pair.2) := by
  letI : PseudoMetricSpace Y :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  exact measurable_rightContinuousPath_eval

/-- Evaluation of a generic right-continuous path at a measurable random
time is measurable. -/
theorem measurable_rightContinuousPath_eval_at
    {Ω Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (path : Ω → RightContinuousPath Y) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω => (path ω).1 (time ω)) := by
  exact measurable_rightContinuousPath_eval.comp (hpath.prodMk htime)

theorem measurable_rightContinuousPath_eval_at_of_pseudoMetrizable
    {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (path : Ω → RightContinuousPath Y) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω => (path ω).1 (time ω)) := by
  exact measurable_rightContinuousPath_eval_of_pseudoMetrizable.comp
    (hpath.prodMk htime)

/-- Time shift of a generic right-continuous path. -/
noncomputable def rightContinuousPathShift
    {Y : Type*} [TopologicalSpace Y]
    (path : RightContinuousPath Y) (time : ℝ) :
    RightContinuousPath Y := by
  refine ⟨fun s => path.1 (time + s), ?_⟩
  intro s
  have hmap : Set.MapsTo (fun u : ℝ => time + u) (Set.Ici s)
      (Set.Ici (time + s)) := by
    intro u hu
    simpa [add_comm] using add_le_add_left hu time
  have hadd : ContinuousWithinAt (fun u : ℝ => time + u) (Set.Ici s) s :=
    (continuousAt_const.add continuousAt_id).continuousWithinAt
  simpa [Function.comp_def] using
    (path.2 (time + s)).comp hadd hmap

@[simp] theorem rightContinuousPathShift_apply
    {Y : Type*} [TopologicalSpace Y]
    (path : RightContinuousPath Y) (time s : ℝ) :
    (rightContinuousPathShift path time).1 s =
      path.1 (time + s) := rfl

/-- The future-path shift is jointly measurable for generic
pseudo-metrizable Borel-valued paths. -/
theorem measurable_rightContinuousPathShift
    {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (fun pair : RightContinuousPath Y × ℝ =>
      rightContinuousPathShift pair.1 pair.2) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.2
  intro s
  exact measurable_rightContinuousPath_eval.comp
    (measurable_fst.prodMk (measurable_snd.add measurable_const))

theorem measurable_rightContinuousPathShift_of_pseudoMetrizable
    {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (fun pair : RightContinuousPath Y × ℝ =>
      rightContinuousPathShift pair.1 pair.2) := by
  letI : PseudoMetricSpace Y :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  exact measurable_rightContinuousPathShift

/-- The whole future of a generic right-continuous path, shifted by a
measurable random time, is measurable as a path-valued random variable. -/
theorem measurable_rightContinuousPathShift_at
    {Ω Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (path : Ω → RightContinuousPath Y) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω =>
      rightContinuousPathShift (path ω) (time ω)) := by
  exact measurable_rightContinuousPathShift.comp (hpath.prodMk htime)

theorem measurable_rightContinuousPathShift_at_of_pseudoMetrizable
    {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (path : Ω → RightContinuousPath Y) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω =>
      rightContinuousPathShift (path ω) (time ω)) := by
  exact measurable_rightContinuousPathShift_of_pseudoMetrizable.comp
    (hpath.prodMk htime)

/-- Evaluation at one upper lattice approximation is jointly measurable in
the right-continuous path and the queried time. -/
theorem measurable_rightContinuous_eval_grid (n : ℕ) :
    Measurable (fun pair : RightContinuousRealPath × ℝ =>
      pair.1.1 (rightTimeGrid n pair.2)) := by
  let index : RightContinuousRealPath × ℝ → ℤ := fun pair =>
    Int.ceil (((n + 1 : ℕ) : ℝ) * pair.2)
  let branch : ℤ → RightContinuousRealPath × ℝ → ℝ := fun k pair =>
    pair.1.1 ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hindex : Measurable index := by
    dsimp [index]
    fun_prop
  have hbranch : ∀ k, Measurable (branch k) := by
    intro k
    dsimp [branch]
    exact ((measurable_pi_apply
      ((k : ℝ) / ((n + 1 : ℕ) : ℝ))).comp measurable_subtype_coe).comp
        measurable_fst
  simpa [index, branch, rightTimeGrid] using
    measurable_apply_of_countable index hindex branch hbranch

/-- Joint evaluation is measurable on right-continuous real paths. -/
theorem measurable_rightContinuous_eval :
    Measurable (fun pair : RightContinuousRealPath × ℝ => pair.1.1 pair.2) := by
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_rightContinuous_eval_grid n)
  exact tendsto_pi_nhds.2 fun pair =>
    (pair.1.2 pair.2).tendsto.comp
      (rightTimeGrid_tendsto_nhdsWithin pair.2)

/-- Consequently, evaluating a right-continuous path at any measurable
real-valued random time is measurable. -/
theorem measurable_rightContinuous_eval_at
    {Ω : Type*} [MeasurableSpace Ω]
    (path : Ω → RightContinuousRealPath) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω => (path ω).1 (time ω)) := by
  exact measurable_rightContinuous_eval.comp (hpath.prodMk htime)

/-- Time shift of a right-continuous path. -/
noncomputable def rightContinuousShift
    (path : RightContinuousRealPath) (time : ℝ) : RightContinuousRealPath := by
  refine ⟨fun s => path.1 (time + s), ?_⟩
  intro s
  have hmap : Set.MapsTo (fun u : ℝ => time + u) (Set.Ici s)
      (Set.Ici (time + s)) := by
    intro u hu
    simpa [add_comm] using add_le_add_left hu time
  have hadd : ContinuousWithinAt (fun u : ℝ => time + u) (Set.Ici s) s :=
    (continuousAt_const.add continuousAt_id).continuousWithinAt
  simpa [Function.comp_def] using
    (path.2 (time + s)).comp hadd hmap

@[simp] theorem rightContinuousShift_apply
    (path : RightContinuousRealPath) (time s : ℝ) :
    (rightContinuousShift path time).1 s = path.1 (time + s) := rfl

/-- The future-path shift is jointly measurable in path and start time. -/
theorem measurable_rightContinuousShift :
    Measurable (fun pair : RightContinuousRealPath × ℝ =>
      rightContinuousShift pair.1 pair.2) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.2
  intro s
  exact measurable_rightContinuous_eval.comp
    (measurable_fst.prodMk (measurable_snd.add measurable_const))

/-- The complete future path beginning at any measurable random time is a
measurable right-continuous-path-valued random variable. -/
theorem measurable_rightContinuousShift_at
    {Ω : Type*} [MeasurableSpace Ω]
    (path : Ω → RightContinuousRealPath) (hpath : Measurable path)
    (time : Ω → ℝ) (htime : Measurable time) :
    Measurable (fun ω => rightContinuousShift (path ω) (time ω)) := by
  exact measurable_rightContinuousShift.comp (hpath.prodMk htime)

end

end Renewal
