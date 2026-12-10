import Renewal.StateDependentThinning

/-!
# All-edge attractive uniformization

For a finite hypergraph, one dominating clock can sample an idle mark, a
common reset of a chosen edge, or a lower-only excess reset.  This file
constructs that finite law and proves its real-valued coordinate projection
identities against the existing single-copy uniformized mark law.
-/

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*}

/-- `none` is idle; `some (edge,false)` is common; and
`some (edge,true)` is lower-only. -/
abbrev GlobalAttractiveMark (H : Hypergraph V) := Option (↥H × Bool)

def globalAttractiveMarkProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (x y : V → ℝ) (Λ : ℝ) :
    GlobalAttractiveMark H → ℝ
  | none => 1 - totalIntensity H coefficient hazard x / Λ
  | some (edge, false) =>
      edgeIntensity coefficient hazard y edge / Λ
  | some (edge, true) =>
      (edgeIntensity coefficient hazard x edge -
        edgeIntensity coefficient hazard y edge) / Λ

def GlobalAttractiveMark.lowerProjection
    {H : Hypergraph V} : GlobalAttractiveMark H → Option ↥H
  | none => none
  | some (edge, _) => some edge

def GlobalAttractiveMark.upperProjection
    {H : Hypergraph V} : GlobalAttractiveMark H → Option ↥H
  | none => none
  | some (edge, false) => some edge
  | some (_, true) => none

theorem globalAttractiveMarkProbability_nonneg
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : totalIntensity H coefficient hazard x ≤ Λ) :
    ∀ mark, 0 ≤
      globalAttractiveMarkProbability H coefficient hazard x y Λ mark := by
  intro mark
  cases mark with
  | none =>
      exact sub_nonneg.mpr ((div_le_one hΛ).2 hBound)
  | some pair =>
      rcases pair with ⟨edge, common⟩
      cases common with
      | false =>
          exact div_nonneg
            (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
              y edge) hΛ.le
      | true =>
          exact div_nonneg
            (sub_nonneg.mpr
              (edgeIntensity_antitone coefficient hazard hcoefficient
                hhazard hanti x y hxy edge)) hΛ.le

theorem sum_globalAttractiveMarkProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (x y : V → ℝ) (Λ : ℝ) :
    ∑ mark, globalAttractiveMarkProbability
      H coefficient hazard x y Λ mark = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hbool (edge : ↥H) :
      ∑ mode : Bool,
          globalAttractiveMarkProbability
            H coefficient hazard x y Λ (some (edge, mode)) =
        edgeIntensity coefficient hazard x edge / Λ := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv]
    simp [globalAttractiveMarkProbability]
    ring
  simp_rw [hbool]
  rw [← Finset.sum_div, sum_subtype_edgeIntensity]
  simp [globalAttractiveMarkProbability]

/-- The normalized all-edge common/excess/idle law. -/
noncomputable def globalAttractiveMarkPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : totalIntensity H coefficient hazard x ≤ Λ) :
    PMF (GlobalAttractiveMark H) :=
  PMF.ofFintype
    (fun mark => ENNReal.ofReal
      (globalAttractiveMarkProbability H coefficient hazard x y Λ mark))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun mark _ =>
          globalAttractiveMarkProbability_nonneg H coefficient hazard
            hcoefficient hhazard hanti x y hxy Λ hΛ hBound mark)]
      rw [sum_globalAttractiveMarkProbability H coefficient hazard x y Λ]
      simp)

@[simp] theorem globalAttractiveMarkPMF_apply
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : totalIntensity H coefficient hazard x ≤ Λ)
    (mark : GlobalAttractiveMark H) :
    globalAttractiveMarkPMF H coefficient hazard hcoefficient hhazard hanti
        x y hxy Λ hΛ hBound mark =
      ENNReal.ofReal
        (globalAttractiveMarkProbability H coefficient hazard x y Λ mark) :=
  rfl

theorem globalAttractiveMarkProbability_lower_fiber
    [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (x y : V → ℝ) (Λ : ℝ)
    (target : Option ↥H) :
    (∑ mark : GlobalAttractiveMark H,
        if target = mark.lowerProjection then
          globalAttractiveMarkProbability H coefficient hazard x y Λ mark
        else 0) =
      uniformizedMarkProbability H coefficient hazard x Λ target := by
  cases target with
  | none =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp [GlobalAttractiveMark.lowerProjection,
        globalAttractiveMarkProbability, uniformizedMarkProbability,
        uniformizedIdleProbability]
  | some target =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp [GlobalAttractiveMark.lowerProjection,
        globalAttractiveMarkProbability, uniformizedMarkProbability,
        uniformizedEventProbability]
      ring

theorem globalAttractiveMarkProbability_upper_fiber
    [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (x y : V → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (target : Option ↥H) :
    (∑ mark : GlobalAttractiveMark H,
        if target = mark.upperProjection then
          globalAttractiveMarkProbability H coefficient hazard x y Λ mark
        else 0) =
      uniformizedMarkProbability H coefficient hazard y Λ target := by
  cases target with
  | none =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp [GlobalAttractiveMark.upperProjection,
        globalAttractiveMarkProbability, uniformizedMarkProbability,
        uniformizedIdleProbability]
      rw [← Finset.sum_div]
      have hsum :
          (∑ edge ∈ H.attach,
            (edgeIntensity coefficient hazard x edge -
              edgeIntensity coefficient hazard y edge)) =
            totalIntensity H coefficient hazard x -
              totalIntensity H coefficient hazard y := by
        rw [Finset.sum_sub_distrib, Finset.sum_attach,
          Finset.sum_attach]
        rfl
      rw [hsum]
      field_simp
      ring
  | some target =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp [GlobalAttractiveMark.upperProjection,
        globalAttractiveMarkProbability, uniformizedMarkProbability,
        uniformizedEventProbability]

theorem totalIntensity_antitone
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) :
    totalIntensity H coefficient hazard y ≤
      totalIntensity H coefficient hazard x := by
  unfold totalIntensity
  exact Finset.sum_le_sum fun edge _ =>
    edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
      x y hxy edge

/-- The lower coordinate of the all-edge common/excess mark law is exactly
the ordinary all-edge uniformized mark law at the lower state. -/
theorem globalAttractiveMarkPMF_map_lowerProjection
    [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : totalIntensity H coefficient hazard x ≤ Λ) :
    (globalAttractiveMarkPMF H coefficient hazard hcoefficient hhazard hanti
        x y hxy Λ hΛ hBound).map GlobalAttractiveMark.lowerProjection =
      uniformizedMarkPMF H coefficient hazard x Λ hΛ hcoefficient hhazard
        hBound := by
  apply PMF.ext
  intro target
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [globalAttractiveMarkPMF_apply]
  calc
    (∑ mark,
        if target = mark.lowerProjection then
          ENNReal.ofReal
            (globalAttractiveMarkProbability H coefficient hazard x y Λ mark)
        else 0) =
        ∑ mark, ENNReal.ofReal
          (if target = mark.lowerProjection then
            globalAttractiveMarkProbability H coefficient hazard x y Λ mark
          else 0) := by
      apply Finset.sum_congr rfl
      intro mark hmark
      split <;> simp
    _ = ENNReal.ofReal
        (∑ mark,
          if target = mark.lowerProjection then
            globalAttractiveMarkProbability H coefficient hazard x y Λ mark
          else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro mark hmark
      split
      · exact globalAttractiveMarkProbability_nonneg H coefficient hazard
          hcoefficient hhazard hanti x y hxy Λ hΛ hBound mark
      · exact le_rfl
    _ = _ := by
      rw [globalAttractiveMarkProbability_lower_fiber,
        uniformizedMarkPMF_apply]

/-- The upper coordinate of the all-edge common/excess mark law is exactly
the ordinary all-edge uniformized mark law at the upper state. -/
theorem globalAttractiveMarkPMF_map_upperProjection
    [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : totalIntensity H coefficient hazard x ≤ Λ) :
    (globalAttractiveMarkPMF H coefficient hazard hcoefficient hhazard hanti
        x y hxy Λ hΛ hBound).map GlobalAttractiveMark.upperProjection =
      uniformizedMarkPMF H coefficient hazard y Λ hΛ hcoefficient hhazard
        ((totalIntensity_antitone H coefficient hazard hcoefficient hhazard
          hanti x y hxy).trans hBound) := by
  apply PMF.ext
  intro target
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [globalAttractiveMarkPMF_apply]
  calc
    (∑ mark,
        if target = mark.upperProjection then
          ENNReal.ofReal
            (globalAttractiveMarkProbability H coefficient hazard x y Λ mark)
        else 0) =
        ∑ mark, ENNReal.ofReal
          (if target = mark.upperProjection then
            globalAttractiveMarkProbability H coefficient hazard x y Λ mark
          else 0) := by
      apply Finset.sum_congr rfl
      intro mark hmark
      split <;> simp
    _ = ENNReal.ofReal
        (∑ mark,
          if target = mark.upperProjection then
            globalAttractiveMarkProbability H coefficient hazard x y Λ mark
          else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro mark hmark
      split
      · exact globalAttractiveMarkProbability_nonneg H coefficient hazard
          hcoefficient hhazard hanti x y hxy Λ hΛ hBound mark
      · exact le_rfl
    _ = _ := by
      rw [globalAttractiveMarkProbability_upper_fiber H coefficient hazard x y
        Λ hΛ, uniformizedMarkPMF_apply]

end

end Renewal.FinitePDMP
