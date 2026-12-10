import Renewal.AgePDETransport
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Definiteness of the bounded age transportation cost

The cost `min 1 (eta |a-b|)` separates probability measures when `eta > 0`.
The proof controls every bounded Lipschitz observable by every coupling, then
uses the Portmanteau characterization of weak convergence.
-/

open MeasureTheory Filter Set

namespace Renewal.AgePDE

noncomputable section

theorem abs_sub_le_boundedAgeCost_mul
    (eta L C : ℝ) (f : ℝ → ℝ)
    (heta : 0 < eta)
    (hlip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hbounded : ∀ a b, |f a - f b| ≤ C) (a b : ℝ) :
    |f a - f b| ≤ max (L / eta) C * boundedAgeCost eta a b := by
  by_cases hsmall : eta * |a - b| ≤ 1
  · rw [boundedAgeCost, min_eq_right hsmall]
    have hmax : L / eta ≤ max (L / eta) C := le_max_left _ _
    have habs : 0 ≤ |a - b| := abs_nonneg _
    have heta0 : 0 ≤ eta := heta.le
    calc
      |f a - f b| ≤ L * |a - b| := hlip a b
      _ = (L / eta) * (eta * |a - b|) := by field_simp
      _ ≤ max (L / eta) C * (eta * |a - b|) :=
        mul_le_mul_of_nonneg_right hmax (mul_nonneg heta0 habs)
  · rw [boundedAgeCost, min_eq_left (le_of_not_ge hsmall)]
    simpa using (hbounded a b).trans (le_max_right (L / eta) C)

/-- Difference of a bounded Lipschitz observable under the two marginals is
controlled by the cost of any concrete probability coupling. -/
theorem abs_integral_sub_integral_le_couplingCost
    (eta L C : ℝ) (f : ℝ → ℝ) (mu nu : Measure ℝ)
    (Gamma : Measure (ℝ × ℝ)) [IsProbabilityMeasure Gamma]
    (heta : 0 < eta)
    (hf : Continuous f)
    (hlip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hbounded : ∀ a b, |f a - f b| ≤ C)
    (hGamma : IsAgeCoupling mu nu Gamma) :
    |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| ≤
      max (L / eta) C * ageCouplingCost eta Gamma := by
  have hfstInt : Integrable (fun p : ℝ × ℝ => f p.1) Gamma := by
    apply Integrable.of_bound (hf.comp continuous_fst).aestronglyMeasurable
      (|f 0| + C)
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      calc
        |f p.1| = |f 0 + (f p.1 - f 0)| := by ring_nf
        _ ≤ |f 0| + |f p.1 - f 0| := abs_add_le _ _
        _ ≤ |f 0| + C := by
          simpa [add_comm] using add_le_add_left (hbounded p.1 0) |f 0|
  have hsndInt : Integrable (fun p : ℝ × ℝ => f p.2) Gamma := by
    apply Integrable.of_bound (hf.comp continuous_snd).aestronglyMeasurable
      (|f 0| + C)
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      calc
        |f p.2| = |f 0 + (f p.2 - f 0)| := by ring_nf
        _ ≤ |f 0| + |f p.2 - f 0| := abs_add_le _ _
        _ ≤ |f 0| + C := by
          simpa [add_comm] using add_le_add_left (hbounded p.2 0) |f 0|
  have hmu : (∫ a, f a ∂mu) = ∫ p, f p.1 ∂Gamma := by
    rw [← hGamma.1]
    exact integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  have hnu : (∫ b, f b ∂nu) = ∫ p, f p.2 ∂Gamma := by
    rw [← hGamma.2]
    exact integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable
  rw [hmu, hnu, ← integral_sub hfstInt hsndInt]
  calc
    |∫ p, f p.1 - f p.2 ∂Gamma| ≤
        ∫ p, |f p.1 - f p.2| ∂Gamma := abs_integral_le_integral_abs
    _ ≤ ∫ p, max (L / eta) C * boundedAgeCost eta p.1 p.2 ∂Gamma := by
      apply integral_mono_ae (hfstInt.sub hsndInt).abs
        ((integrable_boundedAgeCost_pair eta Gamma heta.le).const_mul
          (max (L / eta) C))
      exact ae_of_all _ fun p =>
        abs_sub_le_boundedAgeCost_mul eta L C f heta hlip hbounded p.1 p.2
    _ = max (L / eta) C * ageCouplingCost eta Gamma := by
      rw [integral_const_mul]
      rfl

/-- The same observable estimate holds for the infimum over all probability
couplings; no optimal coupling is required. -/
theorem abs_integral_sub_integral_le_boundedAgeWasserstein
    (eta L C : ℝ) (f : ℝ → ℝ) (mu nu : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (heta : 0 < eta) (hL : 0 ≤ L)
    (hf : Continuous f)
    (hlip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hbounded : ∀ a b, |f a - f b| ≤ C) :
    |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| ≤
      max (L / eta) C * boundedAgeWasserstein eta mu nu := by
  rw [le_iff_forall_pos_lt_add]
  intro epsilon hepsilon
  let K := max (L / eta) C
  have hK : 0 ≤ K :=
    (div_nonneg hL heta.le).trans (le_max_left _ _)
  by_cases hKzero : K = 0
  · let Gamma := mu.prod nu
    letI : IsProbabilityMeasure Gamma := inferInstance
    have hcouple := abs_integral_sub_integral_le_couplingCost eta L C f mu nu
      Gamma heta hf hlip hbounded (product_isAgeCoupling mu nu)
    rw [show max (L / eta) C = K by rfl, hKzero, zero_mul] at hcouple ⊢
    exact hcouple.trans_lt (by simpa using hepsilon)
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hKzero)
    obtain ⟨Gamma, hGamma, hcost⟩ := exists_probabilityAgeCoupling_cost_lt
      eta mu nu (epsilon / K) (div_pos hepsilon hKpos)
    letI : IsProbabilityMeasure Gamma := ⟨hGamma.2⟩
    have hcouple := abs_integral_sub_integral_le_couplingCost eta L C f mu nu
      Gamma heta hf hlip hbounded hGamma.1
    change ageCouplingCost eta Gamma <
      boundedAgeWasserstein eta mu nu + epsilon / K at hcost
    change |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| ≤
      K * ageCouplingCost eta Gamma at hcouple
    change |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| <
      K * boundedAgeWasserstein eta mu nu + epsilon
    calc
      |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| ≤
          K * ageCouplingCost eta Gamma := hcouple
      _ < K * (boundedAgeWasserstein eta mu nu + epsilon / K) :=
        mul_lt_mul_of_pos_left hcost hKpos
      _ = K * boundedAgeWasserstein eta mu nu + epsilon := by field_simp

/-- Vanishing bounded age transportation cost forces equality of every
bounded Lipschitz observable. -/
theorem integral_eq_of_boundedAgeWasserstein_eq_zero
    (eta L C : ℝ) (f : ℝ → ℝ) (mu nu : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (heta : 0 < eta) (hL : 0 ≤ L)
    (hf : Continuous f)
    (hlip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hbounded : ∀ a b, |f a - f b| ≤ C)
    (hzero : boundedAgeWasserstein eta mu nu = 0) :
    (∫ a, f a ∂mu) = ∫ b, f b ∂nu := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro epsilon hepsilon
    let K := max (L / eta) C
    have hK : 0 ≤ K := by
      exact (div_nonneg hL heta.le).trans (le_max_left _ _)
    by_cases hKzero : K = 0
    · let Gamma := mu.prod nu
      letI : IsProbabilityMeasure Gamma := inferInstance
      have h := abs_integral_sub_integral_le_couplingCost eta L C f mu nu Gamma
        heta hf hlip hbounded (product_isAgeCoupling mu nu)
      simpa [K, hKzero] using h.trans (le_add_of_nonneg_right hepsilon.le)
    · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hKzero)
      obtain ⟨Gamma, hGamma, hcost⟩ := exists_probabilityAgeCoupling_cost_lt
        eta mu nu (epsilon / K) (div_pos hepsilon hKpos)
      letI : IsProbabilityMeasure Gamma := ⟨hGamma.2⟩
      have hcouple := abs_integral_sub_integral_le_couplingCost eta L C f mu nu
        Gamma heta hf hlip hbounded hGamma.1
      rw [hzero, zero_add] at hcost
      calc
        |(∫ a, f a ∂mu) - ∫ b, f b ∂nu| ≤
            K * ageCouplingCost eta Gamma := hcouple
        _ ≤ K * (epsilon / K) :=
          (mul_lt_mul_of_pos_left hcost hKpos).le
        _ = epsilon := by field_simp
        _ = 0 + epsilon := by ring
  · exact abs_nonneg _

/-- Definiteness: for positive metric scale, the bounded Wasserstein cost is
zero exactly for equal probability measures. -/
theorem boundedAgeWasserstein_eq_zero_iff
    (eta : ℝ) (mu nu : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (heta : 0 < eta) :
    boundedAgeWasserstein eta mu nu = 0 ↔ mu = nu := by
  constructor
  · intro hzero
    let mup : ProbabilityMeasure ℝ := ⟨mu, inferInstance⟩
    let nup : ProbabilityMeasure ℝ := ⟨nu, inferInstance⟩
    have htend : Tendsto (fun _ : ℕ => mup) atTop (nhds nup) := by
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      intro f hbounded hlip
      obtain ⟨C, hC⟩ := hbounded
      obtain ⟨L, hL⟩ := hlip
      have heq := integral_eq_of_boundedAgeWasserstein_eq_zero eta (L : ℝ) C
        f mu nu heta L.coe_nonneg hL.continuous
        (fun a b => by simpa [Real.dist_eq] using hL.dist_le_mul a b)
        (fun a b => by simpa [Real.dist_eq] using hC a b) hzero
      simp [mup, nup, heq]
    have hconst : Tendsto (fun _ : ℕ => mup) atTop (nhds mup) :=
      tendsto_const_nhds
    have hp : mup = nup := tendsto_nhds_unique hconst htend
    exact congrArg ProbabilityMeasure.toMeasure hp
  · rintro rfl
    exact boundedAgeWasserstein_self eta mu heta.le

/-- Convergence to zero in the bounded age transportation cost implies weak
convergence of probability measures. -/
theorem tendsto_probabilityMeasure_of_boundedAgeWasserstein_tendsto_zero
    {ι : Type*} (F : Filter ι) [F.IsCountablyGenerated]
    (eta : ℝ) (mu : ι → ProbabilityMeasure ℝ)
    (nu : ProbabilityMeasure ℝ) (heta : 0 < eta)
    (hW : Tendsto
      (fun i => boundedAgeWasserstein eta (mu i) nu) F (nhds 0)) :
    Tendsto mu F (nhds nu) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f hbounded hlip
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨L, hL⟩ := hlip
  let K : ℝ := max ((L : ℝ) / eta) C
  have hbound : ∀ i,
      |(∫ a, f a ∂(mu i : Measure ℝ)) - ∫ a, f a ∂(nu : Measure ℝ)| ≤
        K * boundedAgeWasserstein eta (mu i) nu := by
    intro i
    exact abs_integral_sub_integral_le_boundedAgeWasserstein eta (L : ℝ) C
      f (mu i) nu heta L.coe_nonneg hL.continuous
      (fun a b => by simpa [Real.dist_eq] using hL.dist_le_mul a b)
      (fun a b => by simpa [Real.dist_eq] using hC a b)
  have hupper : Tendsto
      (fun i => K * boundedAgeWasserstein eta (mu i) nu) F (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hW)
  apply tendsto_iff_dist_tendsto_zero.2
  simpa [Real.dist_eq] using
    (squeeze_zero (fun i => abs_nonneg _ ) hbound hupper)

end

end Renewal.AgePDE
