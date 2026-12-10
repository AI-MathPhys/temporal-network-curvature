import Mathlib.Probability.Moments.SubGaussian

/-! # Finite colored concentration

This module packages the probability-theoretic part of the manuscript's
dependency-graph argument.  Independence is required only inside each color
class; different classes may be dependent.
-/

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Real

namespace Renewal
namespace Concentration

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A sub-Gaussian estimate remains valid when its variance proxy is enlarged. -/
theorem HasSubgaussianMGF.mono {X : Ω → ℝ} {c d : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hcd : c ≤ d) :
    HasSubgaussianMGF X d μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := h.mgf_le t |>.trans <| by
    apply Real.exp_le_exp.mpr
    gcongr

/-- A finite sum of possibly dependent sub-Gaussian variables.  Iterated
Cauchy--Schwarz gives the square of the sum of proxy standard deviations. -/
theorem hasSubgaussianMGF_sum [IsZeroOrProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, X i ω)
      ((∑ i ∈ s, (c i).sqrt) ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hxi := hX i (Finset.mem_insert_self i s)
      have hrest := ih (fun j hj => hX j (Finset.mem_insert_of_mem hj))
      have hadd := hxi.add hrest
      simpa [Finset.sum_insert hi] using hadd

/-- A color class, represented as a finite subtype. -/
abbrev Fiber (color : ι → κ) (a : κ) := {i : ι // color i = a}

/-- Sum of the variables in one color class. -/
def colorSum [Fintype ι] [DecidableEq κ] (color : ι → κ)
    (X : ι → Ω → ℝ) (a : κ) (ω : Ω) : ℝ :=
  ∑ i with color i = a, X i ω

/-- If each color class is independent, its sum has the sum of the individual
variance proxies. -/
theorem colorSum_hasSubgaussianMGF [Fintype ι] [DecidableEq κ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) (a : κ) :
    HasSubgaussianMGF (colorSum color X a)
      (∑ i with color i = a, c i) μ := by
  classical
  let s : Finset (Fiber color a) := Finset.univ
  have hs := HasSubgaussianMGF.sum_of_iIndepFun (hIndep a)
    (s := s) (c := fun i : Fiber color a => c i)
    (fun i _ => hX i)
  have hfun : (fun ω => ∑ i : Fiber color a, X i ω) = colorSum color X a := by
    funext ω
    exact (Finset.sum_subtype (Finset.univ.filter fun i => color i = a)
      (by simp) (fun i => X i ω)).symm
  have hproxy : (∑ i : Fiber color a, c i) = ∑ i with color i = a, c i :=
    (Finset.sum_subtype (Finset.univ.filter fun i => color i = a)
      (by simp) c).symm
  simpa [s, hfun, hproxy] using hs

/-- Chromatic sub-Gaussian estimate: color classes are summed with no
independence assumption between distinct colors. -/
theorem colored_sum_hasSubgaussianMGF [Fintype ι] [Fintype κ] [DecidableEq κ]
    [IsZeroOrProbabilityMeasure μ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω => ∑ a, colorSum color X a ω)
      ((∑ a, (∑ i with color i = a, c i).sqrt) ^ 2) μ := by
  classical
  simpa using hasSubgaussianMGF_sum Finset.univ (colorSum color X)
    (fun a => ∑ i with color i = a, c i)
    (fun a _ => colorSum_hasSubgaussianMGF color X c hIndep hX a)

set_option linter.unusedSectionVars false in
/-- Summing over all color classes sums every vertex exactly once. -/
theorem sum_colorSum [Fintype ι] [Fintype κ] [DecidableEq κ]
    (color : ι → κ) (X : ι → Ω → ℝ) (ω : Ω) :
    ∑ a, colorSum color X a ω = ∑ i, X i ω := by
  classical
  simp only [colorSum]
  rw [Finset.sum_fiberwise]

/-- The chromatic proxy is bounded by the number of colors times the total
individual proxy.  This is the Cauchy--Schwarz step behind effective degree. -/
theorem chromaticProxy_le [Fintype ι] [Fintype κ] [DecidableEq κ]
    (color : ι → κ) (c : ι → ℝ≥0) :
    (∑ a, (∑ i with color i = a, c i).sqrt) ^ 2
      ≤ Fintype.card κ * ∑ i, c i := by
  classical
  let classProxy : κ → ℝ≥0 := fun a => ∑ i with color i = a, c i
  have hcs := NNReal.sum_sqrt_mul_sqrt_le Finset.univ classProxy (fun _ => 1)
  have hpartition : ∑ a, classProxy a = ∑ i, c i := by
    simp only [classProxy]
    rw [Finset.sum_fiberwise]
  have hcard : ∑ _a : κ, (1 : ℝ≥0) = Fintype.card κ := by simp
  rw [hpartition, hcard] at hcs
  simp only [NNReal.sqrt_one, mul_one] at hcs
  have htotal := NNReal.sq_sqrt (∑ i, c i)
  have hcolors := NNReal.sq_sqrt (Fintype.card κ : ℝ≥0)
  calc
    (∑ a, (∑ i with color i = a, c i).sqrt) ^ 2
        ≤ ((∑ i, c i).sqrt * (Fintype.card κ : ℝ≥0).sqrt) ^ 2 := by
          gcongr
    _ = Fintype.card κ * ∑ i, c i := by
      rw [mul_pow, htotal, hcolors]
      ring

/-- Final dependency-coloring estimate with the conventional `q * Σ cᵢ`
proxy. -/
theorem dependencyGraph_subgaussian [Fintype ι] [Fintype κ] [DecidableEq κ]
    [IsZeroOrProbabilityMeasure μ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω => ∑ i, X i ω)
      (Fintype.card κ * ∑ i, c i) μ := by
  classical
  have h := colored_sum_hasSubgaussianMGF color X c hIndep hX
  have h' : HasSubgaussianMGF (fun ω => ∑ i, X i ω)
      ((∑ a, (∑ i with color i = a, c i).sqrt) ^ 2) μ :=
    h.congr (ae_of_all _ fun ω => sum_colorSum color X ω)
  exact Renewal.Concentration.HasSubgaussianMGF.mono h' (chromaticProxy_le color c)

/-- Scaled form, used for empirical averages. -/
theorem dependencyGraph_scaled_subgaussian [Fintype ι] [Fintype κ] [DecidableEq κ]
    [IsZeroOrProbabilityMeasure μ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) (scale : ℝ) :
    HasSubgaussianMGF (fun ω => scale * ∑ i, X i ω)
      (⟨scale ^ 2, sq_nonneg scale⟩ * (Fintype.card κ * ∑ i, c i)) μ := by
  exact (dependencyGraph_subgaussian color X c hIndep hX).const_mul scale

/-- Chernoff right-tail consequence of the dependency-coloring estimate. -/
theorem dependencyGraph_rightTail [Fintype ι] [Fintype κ] [DecidableEq κ]
    [IsZeroOrProbabilityMeasure μ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i, X i ω}
      ≤ Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) := by
  exact (dependencyGraph_subgaussian color X c hIndep hX).measure_ge_le hε

/-- Two-sided Chernoff consequence of the dependency-coloring estimate. -/
theorem dependencyGraph_twoSidedTail [Fintype ι] [Fintype κ] [DecidableEq κ]
    [IsZeroOrProbabilityMeasure μ]
    (color : ι → κ) (X : ι → Ω → ℝ) (c : ι → ℝ≥0)
    (hIndep : ∀ a, iIndepFun (fun i : Fiber color a => X i) μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) := by
  let S : Ω → ℝ := fun ω => ∑ i, X i ω
  have hsub : HasSubgaussianMGF S (Fintype.card κ * ∑ i, c i) μ :=
    dependencyGraph_subgaussian color X c hIndep hX
  have hright : μ.real {ω | ε ≤ S ω} ≤
      Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) :=
    hsub.measure_ge_le hε
  have hleft : μ.real {ω | ε ≤ -S ω} ≤
      Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) := by
    simpa using hsub.neg.measure_ge_le hε
  have hevent : {ω | ε ≤ |S ω|} = {ω | ε ≤ S ω} ∪ {ω | ε ≤ -S ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hs : 0 ≤ S ω
      · left
        simpa [abs_of_nonneg hs] using h
      · right
        simpa [abs_of_neg (lt_of_not_ge hs)] using h
    · rintro (h | h)
      · exact h.trans (le_abs_self (S ω))
      · have hneg : -S ω ≤ |S ω| := by
          simpa [abs_neg] using le_abs_self (-S ω)
        exact h.trans hneg
  rw [show {ω | ε ≤ |∑ i, X i ω|} = {ω | ε ≤ |S ω|} by rfl, hevent]
  calc
    μ.real ({ω | ε ≤ S ω} ∪ {ω | ε ≤ -S ω}) ≤
        μ.real {ω | ε ≤ S ω} + μ.real {ω | ε ≤ -S ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) +
        Real.exp (-ε ^ 2 / (2 * (Fintype.card κ * ∑ i, c i))) :=
      add_le_add hright hleft
    _ = _ := by ring

end Concentration
end Renewal
