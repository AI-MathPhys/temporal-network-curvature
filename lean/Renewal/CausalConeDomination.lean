import Renewal.CausalCone
import Renewal.CausalConeMoments
import Renewal.BatchBirthLaw

/-!
# Coupling transfer for causal-cone moments

The graphical exploration is compared in the manuscript with a batch-birth
process on a common probability space.  This file proves the complete
measure-theoretic transfer from such a pathwise coupling to the two displayed
moment bounds.  Thus no expectation or square-moment step remains hidden in
the stochastic-domination argument.
-/

open MeasureTheory

namespace Renewal.CausalConeDomination

noncomputable section

/-- A nonnegative random variable `K` is pathwise dominated by `Z` on a
common probability space.  This is the constructive coupling form of the
stochastic order used for the causal cone. -/
def CoupledNonnegativeDomination
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K Z : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂μ, 0 ≤ K ω ∧ K ω ≤ Z ω)

theorem coupledNonnegativeDomination_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K Z : Ω → ℝ}
    (hdom : CoupledNonnegativeDomination μ K Z)
    (hK : Integrable K μ) (hZ : Integrable Z μ) :
    ∫ ω, K ω ∂μ ≤ ∫ ω, Z ω ∂μ := by
  exact integral_mono_ae hK hZ (hdom.mono fun _ hω => hω.2)

theorem coupledNonnegativeDomination_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K Z : Ω → ℝ}
    (hdom : CoupledNonnegativeDomination μ K Z) :
    ∀ᵐ ω ∂μ, K ω ^ 2 ≤ Z ω ^ 2 := by
  filter_upwards [hdom] with ω hω
  have hZnonneg : 0 ≤ Z ω := hω.1.trans hω.2
  nlinarith

theorem coupledNonnegativeDomination_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K Z : Ω → ℝ}
    (hdom : CoupledNonnegativeDomination μ K Z)
    (hKsq : Integrable (fun ω => K ω ^ 2) μ)
    (hZsq : Integrable (fun ω => Z ω ^ 2) μ) :
    ∫ ω, K ω ^ 2 ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ := by
  exact integral_mono_ae hKsq hZsq
    (coupledNonnegativeDomination_sq hdom)

/-- Exact transfer from a coupled batch-birth random variable with the
manuscript's first two moments to the two causal-cone estimates. -/
theorem causalCone_moments_of_coupled_batchBirth
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K Z : Ω → ℝ) (s q γ t : ℝ)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (hdom : CoupledNonnegativeDomination μ K Z)
    (hK : Integrable K μ) (hZ : Integrable Z μ)
    (hKsq : Integrable (fun ω => K ω ^ 2) μ)
    (hZsq : Integrable (fun ω => Z ω ^ 2) μ)
    (hZmean :
      (∫ ω, Z ω ∂μ) = CausalConeMoments.firstMoment s γ t)
    (hZsecond :
      (∫ ω, Z ω ^ 2 ∂μ) =
        CausalConeMoments.secondMoment s q γ t) :
    (∫ ω, K ω ∂μ) ≤ s * Real.exp (γ * t) ∧
      (∫ ω, K ω ^ 2 ∂μ) ≤
        (s ^ 2 + q * s) * Real.exp (2 * γ * t) := by
  constructor
  · calc
      (∫ ω, K ω ∂μ) ≤ ∫ ω, Z ω ∂μ :=
        coupledNonnegativeDomination_integral_le hdom hK hZ
      _ = CausalConeMoments.firstMoment s γ t := hZmean
      _ = s * Real.exp (γ * t) := rfl
  · calc
      (∫ ω, K ω ^ 2 ∂μ) ≤ ∫ ω, Z ω ^ 2 ∂μ :=
        coupledNonnegativeDomination_secondMoment_le hdom hKsq hZsq
      _ = CausalConeMoments.secondMoment s q γ t := hZsecond
      _ ≤ (s ^ 2 + q * s) * Real.exp (2 * γ * t) :=
        CausalConeMoments.secondMoment_le s q γ t hs hq hγ ht

/-- The concrete shifted-geometric construction discharges all
batch-birth-law and moment premises.  The sole stochastic premise left is
the pathwise graphical coupling `K ≤ Z`. -/
theorem causalCone_moments_of_concrete_batchBirthCoupling
    (d : ℕ) (q γ t : ℝ)
    (hq : 0 ≤ q) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (K : (Fin d → ℕ) → ℝ)
    (hKmeas : AEStronglyMeasurable K
      (BatchBirthLaw.batchBirthLaw d γ t hγ ht))
    (hdom : CoupledNonnegativeDomination
      (BatchBirthLaw.batchBirthLaw d γ t hγ ht) K
      (BatchBirthLaw.batchBirthPopulation q)) :
    (∫ sample, K sample
        ∂BatchBirthLaw.batchBirthLaw d γ t hγ ht) ≤
        ((d : ℝ) * q) * Real.exp (γ * t) ∧
      (∫ sample, K sample ^ 2
        ∂BatchBirthLaw.batchBirthLaw d γ t hγ ht) ≤
        ((((d : ℝ) * q) ^ 2 + q * ((d : ℝ) * q)) *
          Real.exp (2 * γ * t)) := by
  let μ := BatchBirthLaw.batchBirthLaw d γ t hγ ht
  let Z : (Fin d → ℕ) → ℝ :=
    BatchBirthLaw.batchBirthPopulation q
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact BatchBirthLaw.batchBirthLaw_isProbability d γ t hγ ht
  have hZmem : MemLp Z 2 μ :=
    BatchBirthLaw.batchBirthPopulation_memLp_two d q γ t hγ ht
  have hKmem : MemLp K 2 μ := by
    apply hZmem.of_le hKmeas
    filter_upwards [hdom] with sample hsample
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hsample.1,
      abs_of_nonneg (hsample.1.trans hsample.2)]
    exact hsample.2
  have hKint : Integrable K μ := hKmem.integrable one_le_two
  have hZint : Integrable Z μ := hZmem.integrable one_le_two
  have hKsq : Integrable (fun sample => K sample ^ 2) μ :=
    hKmem.integrable_sq
  have hZsq : Integrable (fun sample => Z sample ^ 2) μ :=
    hZmem.integrable_sq
  exact causalCone_moments_of_coupled_batchBirth μ K Z
    ((d : ℝ) * q) q γ t (mul_nonneg (Nat.cast_nonneg d) hq)
    hq hγ ht hdom hKint hZint hKsq hZsq
    (BatchBirthLaw.integral_batchBirthPopulation d q γ t hγ ht)
    (BatchBirthLaw.integral_batchBirthPopulation_sq d q γ t hγ ht)

/-- Real-valued size of the marked finite-horizon causal cone. -/
def coneSize
    {V I : Type*} [DecidableEq V] [DecidableEq I]
    (seed : Finset V) (proposals : List (I × Hyperedge V)) : ℝ :=
  ((CausalCone.marked seed proposals).1.card : ℝ)

theorem coneSize_nonneg
    {V I : Type*} [DecidableEq V] [DecidableEq I]
    (seed : Finset V) (proposals : List (I × Hyperedge V)) :
    0 ≤ coneSize seed proposals := by
  exact Nat.cast_nonneg _

theorem coneSize_le_of_edge_card
    {V I : Type*} [DecidableEq V] [DecidableEq I]
    (seed : Finset V) (proposals : List (I × Hyperedge V)) (m : ℕ)
    (hedges : ∀ proposal ∈ proposals, proposal.2.card ≤ m) :
    coneSize seed proposals ≤
      (seed.card : ℝ) + (proposals.length : ℝ) * ((m - 1 : ℕ) : ℝ) := by
  rw [coneSize, CausalCone.marked_fst]
  have hnat :=
    CausalCone.card_vertices_le seed (proposals.map Prod.snd) m
      (by
        intro edge hedge
        rw [List.mem_map] at hedge
        obtain ⟨proposal, hproposal, rfl⟩ := hedge
        exact hedges proposal hproposal)
  simpa using (Nat.cast_le.mpr hnat : ((
    CausalCone.vertices seed (proposals.map Prod.snd)).card : ℝ) ≤
      (seed.card + (proposals.map Prod.snd).length * (m - 1) : ℕ))

end

end Renewal.CausalConeDomination
