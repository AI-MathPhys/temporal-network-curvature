import Renewal.BirthDeathHitting
import Renewal.CollectivePotential

/-!
# Finite continuous-time birth--death chains

This file gives an operational expectation semantics for finite birth--death
chains.  The `n`-step quantity is the expected accumulated holding time before
hitting the target, truncated after `n` jumps.  Its monotone limit is the CTMC
mean hitting time.  We prove the first-step equation and identify that limit
with the exact potential sums from `Renewal.BirthDeathHitting`.
-/

open Filter Topology
open scoped BigOperators

namespace Renewal.FiniteCTMC

/-- A finite birth--death rate family on `{0, ..., d}`. -/
structure BirthDeathRates (d : ℕ) where
  birth : ℕ → ℝ
  death : ℕ → ℝ
  birth_nonneg : ∀ k, k ≤ d → 0 ≤ birth k
  death_nonneg : ∀ k, k ≤ d → 0 ≤ death k
  birth_pos : ∀ k, k < d → 0 < birth k
  death_pos : ∀ k, 0 < k → k ≤ d → 0 < death k
  birth_top : birth d = 0
  death_zero : death 0 = 0

variable {d : ℕ}

/-- Upper neighbor, reflected at the upper endpoint. -/
def up (d k : ℕ) : ℕ := if k < d then k + 1 else k

/-- Lower neighbor, automatically reflected at zero by truncated subtraction. -/
def down (k : ℕ) : ℕ := k - 1

theorem up_le (d k : ℕ) (hk : k ≤ d) : up d k ≤ d := by
  unfold up
  split <;> omega

theorem down_le (d k : ℕ) (hk : k ≤ d) : down k ≤ d := by
  unfold down
  omega

theorem exitRate_pos (rates : BirthDeathRates d) {k : ℕ}
    (hk : k ≤ d) (hd : 0 < d) : 0 < rates.birth k + rates.death k := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · rw [rates.death_zero]
    simpa using rates.birth_pos 0 hd
  · by_cases hkd : k < d
    · exact add_pos_of_pos_of_nonneg (rates.birth_pos k hkd)
        (rates.death_nonneg k hk)
    · have hkeq : k = d := by omega
      rw [hkeq, rates.birth_top]
      simpa using rates.death_pos d hd le_rfl

/-- One first-step update for expected accumulated holding time.  The target
is absorbing; elsewhere the mean holding time is the reciprocal exit rate. -/
noncomputable def firstStep (rates : BirthDeathRates d) (target : ℕ)
    (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = target then 0
  else
    1 / (rates.birth k + rates.death k) +
      rates.birth k / (rates.birth k + rates.death k) * u (up d k) +
      rates.death k / (rates.birth k + rates.death k) * u (down k)

/-- Finite-horizon expected time accumulated before the target. -/
noncomputable def truncatedMean (rates : BirthDeathRates d) (target : ℕ) :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => firstStep rates target (truncatedMean rates target n) k

/-- The CTMC mean hitting time is the monotone limit of its finite-horizon
expectations. -/
noncomputable def meanHittingTime (rates : BirthDeathRates d)
    (target k : ℕ) : ℝ :=
  ⨆ n : ℕ, truncatedMean rates target n k

/-- Generator/first-step characterization on the finite state interval. -/
def IsMeanHittingTime (rates : BirthDeathRates d) (target : ℕ)
    (u : ℕ → ℝ) : Prop :=
  u target = 0 ∧
    ∀ k, k ≤ d → k ≠ target →
      rates.birth k * (u (up d k) - u k) +
        rates.death k * (u (down k) - u k) = -1

theorem firstStep_nonneg (rates : BirthDeathRates d) (target : ℕ)
    {u : ℕ → ℝ} (hu : ∀ k, k ≤ d → 0 ≤ u k)
    {k : ℕ} (hk : k ≤ d) (hd : 0 < d) :
    0 ≤ firstStep rates target u k := by
  unfold firstStep
  split
  · exact le_rfl
  · have hrate := exitRate_pos rates hk hd
    have hb : 0 ≤ rates.birth k / (rates.birth k + rates.death k) :=
      div_nonneg (rates.birth_nonneg k hk) hrate.le
    have hδ : 0 ≤ rates.death k / (rates.birth k + rates.death k) :=
      div_nonneg (rates.death_nonneg k hk) hrate.le
    exact add_nonneg
      (add_nonneg (one_div_nonneg.mpr hrate.le)
        (mul_nonneg hb (hu _ (up_le d k hk))))
      (mul_nonneg hδ (hu _ (down_le d k hk)))

theorem firstStep_mono (rates : BirthDeathRates d) (target : ℕ)
    {u v : ℕ → ℝ} (huv : ∀ k, k ≤ d → u k ≤ v k)
    {k : ℕ} (hk : k ≤ d) (hd : 0 < d) :
    firstStep rates target u k ≤ firstStep rates target v k := by
  unfold firstStep
  split
  · exact le_rfl
  · have hrate := exitRate_pos rates hk hd
    have hb : 0 ≤ rates.birth k / (rates.birth k + rates.death k) :=
      div_nonneg (rates.birth_nonneg k hk) hrate.le
    have hδ : 0 ≤ rates.death k / (rates.birth k + rates.death k) :=
      div_nonneg (rates.death_nonneg k hk) hrate.le
    gcongr
    · exact huv _ (up_le d k hk)
    · exact huv _ (down_le d k hk)

theorem truncatedMean_nonneg (rates : BirthDeathRates d) (target : ℕ)
    (hd : 0 < d) :
    ∀ n k, k ≤ d → 0 ≤ truncatedMean rates target n k := by
  intro n
  induction n with
  | zero => intro k hk; simp [truncatedMean]
  | succ n ih =>
      intro k hk
      rw [truncatedMean]
      exact firstStep_nonneg rates target (fun l hl => ih l hl) hk hd

theorem truncatedMean_mono (rates : BirthDeathRates d) (target : ℕ)
    (hd : 0 < d) (k : ℕ) (hk : k ≤ d) :
    Monotone (fun n => truncatedMean rates target n k) := by
  have hstep : ∀ n l, l ≤ d → truncatedMean rates target n l ≤
      truncatedMean rates target (n + 1) l := by
    intro n
    induction n with
    | zero =>
        intro l hl
        exact truncatedMean_nonneg rates target hd 1 l hl
    | succ n ih =>
        intro l hl
        rw [truncatedMean, truncatedMean]
        exact firstStep_mono rates target (fun q hq => ih q hq) hl hd
  apply monotone_nat_of_le_succ
  intro n
  exact hstep n k hk

theorem firstStep_eq_iff_generator (rates : BirthDeathRates d)
    (target : ℕ) {u : ℕ → ℝ} {k : ℕ}
    (hk : k ≤ d) (hd : 0 < d) (hkt : k ≠ target) :
    u k = firstStep rates target u k ↔
      rates.birth k * (u (up d k) - u k) +
        rates.death k * (u (down k) - u k) = -1 := by
  have hrate := exitRate_pos rates hk hd
  simp only [firstStep, if_neg hkt]
  field_simp [hrate.ne']
  constructor <;> intro h <;> nlinarith

theorem isMeanHittingTime_iff_fixed (rates : BirthDeathRates d)
    (target : ℕ) (htarget : target ≤ d) (hd : 0 < d) (u : ℕ → ℝ) :
    IsMeanHittingTime rates target u ↔
      ∀ k, k ≤ d → u k = firstStep rates target u k := by
  constructor
  · rintro ⟨ht, hgen⟩ k hk
    by_cases hkt : k = target
    · subst k
      simp [firstStep, ht]
    · exact (firstStep_eq_iff_generator rates target hk hd hkt).2
        (hgen k hk hkt)
  · intro hfix
    refine ⟨?_, ?_⟩
    · have := hfix target htarget
      simpa [firstStep] using this
    · intro k hk hkt
      exact (firstStep_eq_iff_generator rates target hk hd hkt).1
        (hfix k hk)

theorem truncatedMean_le_fixed (rates : BirthDeathRates d)
    (target : ℕ) (hd : 0 < d) {u : ℕ → ℝ}
    (hu0 : ∀ k, k ≤ d → 0 ≤ u k)
    (hfix : ∀ k, k ≤ d → u k = firstStep rates target u k) :
    ∀ n k, k ≤ d → truncatedMean rates target n k ≤ u k := by
  intro n
  induction n with
  | zero => intro k hk; simpa [truncatedMean] using hu0 k hk
  | succ n ih =>
      intro k hk
      rw [truncatedMean, hfix k hk]
      exact firstStep_mono rates target (fun l hl => ih l hl) hk hd

theorem truncatedMean_tendsto_meanHittingTime (rates : BirthDeathRates d)
    (target : ℕ) (hd : 0 < d) {u : ℕ → ℝ}
    (hu0 : ∀ k, k ≤ d → 0 ≤ u k)
    (hfix : ∀ k, k ≤ d → u k = firstStep rates target u k)
    {k : ℕ} (hk : k ≤ d) :
    Tendsto (fun n => truncatedMean rates target n k) atTop
      (𝓝 (meanHittingTime rates target k)) := by
  unfold meanHittingTime
  apply tendsto_atTop_ciSup (truncatedMean_mono rates target hd k hk)
  exact ⟨u k, by
    rintro _ ⟨n, rfl⟩
    exact truncatedMean_le_fixed rates target hd hu0 hfix n k hk⟩

theorem meanHittingTime_fixed (rates : BirthDeathRates d)
    (target : ℕ) (hd : 0 < d) {u : ℕ → ℝ}
    (hu0 : ∀ k, k ≤ d → 0 ≤ u k)
    (hfix : ∀ k, k ≤ d → u k = firstStep rates target u k) :
    ∀ k, k ≤ d → meanHittingTime rates target k =
      firstStep rates target (meanHittingTime rates target) k := by
  intro k hk
  have hleft := (truncatedMean_tendsto_meanHittingTime rates target hd hu0 hfix hk).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => truncatedMean rates target (n + 1) k) atTop
    (𝓝 (meanHittingTime rates target k)) at hleft
  have hrec : (fun n => truncatedMean rates target (n + 1) k) =
      fun n => firstStep rates target (truncatedMean rates target n) k := by
    funext n
    rw [truncatedMean]
  rw [hrec] at hleft
  by_cases hkt : k = target
  · subst k
    have hzero : meanHittingTime rates target target = 0 := by
      have hz : 0 = meanHittingTime rates target target := by
        simpa [firstStep] using hleft
      exact hz.symm
    simp [firstStep, hzero]
  · have hup := truncatedMean_tendsto_meanHittingTime rates target hd hu0 hfix
      (up_le d k hk)
    have hdown := truncatedMean_tendsto_meanHittingTime rates target hd hu0 hfix
      (down_le d k hk)
    have hright : Tendsto
        (fun n => firstStep rates target (truncatedMean rates target n) k)
        atTop (𝓝 (firstStep rates target (meanHittingTime rates target) k)) := by
      simp only [firstStep, if_neg hkt]
      exact (tendsto_const_nhds.add
        (tendsto_const_nhds.mul hup)).add
          (tendsto_const_nhds.mul hdown)
    exact tendsto_nhds_unique hleft hright

theorem meanHittingTime_isMeanHittingTime (rates : BirthDeathRates d)
    (target : ℕ) (htarget : target ≤ d) (hd : 0 < d) {u : ℕ → ℝ}
    (hu0 : ∀ k, k ≤ d → 0 ≤ u k)
    (hu : IsMeanHittingTime rates target u) :
    IsMeanHittingTime rates target (meanHittingTime rates target) := by
  apply (isMeanHittingTime_iff_fixed rates target htarget hd _).2
  exact meanHittingTime_fixed rates target hd hu0
    ((isMeanHittingTime_iff_fixed rates target htarget hd u).1 hu)

/-- The exact two-sided potential formula, selecting the appropriate side of
the target. -/
noncomputable def exactHittingFormula (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (target k : ℕ) : ℝ :=
  if k ≤ target then
    BirthDeathHitting.upwardHittingFormula rates.birth ω k target
  else
    BirthDeathHitting.downwardHittingFormula rates.death ω d k target

@[simp] theorem exactHittingFormula_target (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (target : ℕ) :
    exactHittingFormula rates ω target target = 0 := by
  simp [exactHittingFormula]

theorem exactHittingFormula_eq_upward (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (target k : ℕ) (hk : k ≤ target) :
    exactHittingFormula rates ω target k =
      BirthDeathHitting.upwardHittingFormula rates.birth ω k target := by
  simp [exactHittingFormula, hk]

theorem exactHittingFormula_eq_downward (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (target k : ℕ) (hk : target < k) :
    exactHittingFormula rates ω target k =
      BirthDeathHitting.downwardHittingFormula rates.death ω d k target := by
  simp [exactHittingFormula, Nat.not_le.mpr hk]

theorem exactHittingFormula_eq_downward_of_le (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (target k : ℕ) (hk : target ≤ k) :
    exactHittingFormula rates ω target k =
      BirthDeathHitting.downwardHittingFormula rates.death ω d k target := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [exactHittingFormula]
  · exact exactHittingFormula_eq_downward rates ω target k hlt

theorem exactHittingFormula_nonneg (rates : BirthDeathRates d)
    (ω : ℕ → ℝ) (hω : ∀ k, k ≤ d → 0 < ω k)
    (target k : ℕ) (htarget : target ≤ d) (hk : k ≤ d) :
    0 ≤ exactHittingFormula rates ω target k := by
  by_cases hside : k ≤ target
  · rw [exactHittingFormula_eq_upward rates ω target k hside]
    unfold BirthDeathHitting.upwardHittingFormula
    apply Finset.sum_nonneg
    intro l hl
    have hlt : l < target := (Finset.mem_Ico.mp hl).2
    have hld : l < d := lt_of_lt_of_le hlt htarget
    unfold BirthDeathHitting.upwardTerm BirthDeathHitting.prefixWeight
    exact div_nonneg
      (Finset.sum_nonneg fun q hq => (hω q (by
        have := Finset.mem_range.mp hq
        omega)).le)
      (mul_nonneg (rates.birth_pos l hld).le (hω l hld.le).le)
  · have htk : target < k := Nat.lt_of_not_ge hside
    rw [exactHittingFormula_eq_downward rates ω target k htk]
    unfold BirthDeathHitting.downwardHittingFormula
    apply Finset.sum_nonneg
    intro l hl
    have htl : target < l := (Finset.mem_Ioc.mp hl).1
    have hlk : l ≤ k := (Finset.mem_Ioc.mp hl).2
    have hld : l ≤ d := hlk.trans hk
    unfold BirthDeathHitting.downwardTerm BirthDeathHitting.tailWeight
    exact div_nonneg
      (Finset.sum_nonneg fun q hq => (hω q (Finset.mem_Icc.mp hq).2).le)
      (mul_nonneg (rates.death_pos l (by omega) hld).le (hω l hld).le)

/-- The exact potential sum satisfies the CTMC generator equation on both
sides of the absorbing target. -/
theorem exactHittingFormula_isMeanHittingTime
    (rates : BirthDeathRates d) (ω : ℕ → ℝ)
    (hω : ∀ k, k ≤ d → 0 < ω k)
    (hDB : ∀ k, k < d →
      rates.birth k * ω k = rates.death (k + 1) * ω (k + 1))
    (target : ℕ) (htarget : target ≤ d) :
    IsMeanHittingTime rates target (exactHittingFormula rates ω target) := by
  refine ⟨exactHittingFormula_target rates ω target, ?_⟩
  intro k hk hkt
  rcases lt_or_gt_of_ne hkt with hkt' | htk
  · have hkd : k < d := lt_of_lt_of_le hkt' htarget
    have hup : up d k = k + 1 := by simp [up, hkd]
    have hdown : down k = k - 1 := rfl
    rw [hup, hdown,
      exactHittingFormula_eq_upward rates ω target k hkt'.le,
      exactHittingFormula_eq_upward rates ω target (k + 1) (by omega),
      exactHittingFormula_eq_upward rates ω target (k - 1) (by omega)]
    rcases k.eq_zero_or_pos with rfl | hk0
    · rw [rates.death_zero]
      simpa using BirthDeathHitting.upward_formula_zero_boundary_equation
        rates.birth ω hkt' (rates.birth_pos 0 hkd).ne'
          (hω 0 (by omega)).ne'
    · exact BirthDeathHitting.upward_formula_backward_equation
        rates.birth rates.death ω hk0 hkt'
        (rates.birth_pos k hkd).ne'
        (rates.birth_pos (k - 1) (by omega)).ne'
        (rates.death_pos k hk0 hk).ne'
        (hω k hk).ne' (hω (k - 1) (by omega)).ne'
        (by simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0.ne')]
          using hDB (k - 1) (by omega))
  · by_cases htop : k = d
    · subst k
      have htargetd : target < d := htk
      have hup : up d d = d := by simp [up]
      have hdown : down d = d - 1 := rfl
      rw [hup, hdown, rates.birth_top,
        exactHittingFormula_eq_downward rates ω target d htargetd,
        exactHittingFormula_eq_downward_of_le rates ω target (d - 1) (by omega)]
      simpa using BirthDeathHitting.downward_formula_top_boundary_equation
        rates.death ω htargetd (rates.death_pos d (by omega) le_rfl).ne'
          (hω d le_rfl).ne'
    · have hkd : k < d := lt_of_le_of_ne hk htop
      have hup : up d k = k + 1 := by simp [up, hkd]
      have hdown : down k = k - 1 := rfl
      rw [hup, hdown,
        exactHittingFormula_eq_downward rates ω target k htk,
        exactHittingFormula_eq_downward rates ω target (k + 1) (by omega),
        exactHittingFormula_eq_downward_of_le rates ω target (k - 1) (by omega)]
      exact BirthDeathHitting.downward_formula_backward_equation
        rates.birth rates.death ω htk hkd
        (rates.death_pos k (by omega) hk).ne'
        (rates.death_pos (k + 1) (by omega) (by omega)).ne'
        (hω k hk).ne' (hω (k + 1) (by omega)).ne'
        (hDB k hkd)

/-- Uniqueness of the generator solution on the whole finite interval. -/
theorem meanHittingTime_unique (rates : BirthDeathRates d)
    (target : ℕ) (htarget : target ≤ d) {u v : ℕ → ℝ}
    (hu : IsMeanHittingTime rates target u)
    (hv : IsMeanHittingTime rates target v) :
    ∀ k, k ≤ d → u k = v k := by
  intro k hk
  by_cases hside : k ≤ target
  · have toUpward (w : ℕ → ℝ) (hw : IsMeanHittingTime rates target w) :
        BirthDeathHitting.IsUpwardMeanHittingTime
          rates.birth rates.death target w := by
      refine ⟨hw.1, ?_, ?_⟩
      · intro ht0
        have hgen := hw.2 0 (by omega) (by omega)
        have hup : up d 0 = 1 := by simp [up, lt_of_lt_of_le ht0 htarget]
        simpa [hup, down, rates.death_zero] using hgen
      · intro l hl0 hlt
        have hld : l < d := lt_of_lt_of_le hlt htarget
        have hgen := hw.2 l hld.le (by omega)
        simpa [up, hld, down] using hgen
    exact BirthDeathHitting.upward_meanHittingTime_unique
      rates.birth rates.death target u v
      (fun l hlt => (rates.birth_pos l (lt_of_lt_of_le hlt htarget)).ne')
      (toUpward u hu) (toUpward v hv) k hside
  · have htk : target < k := Nat.lt_of_not_ge hside
    have toDownward (w : ℕ → ℝ) (hw : IsMeanHittingTime rates target w) :
        BirthDeathHitting.IsDownwardMeanHittingTime
          rates.birth rates.death d target w := by
      refine ⟨hw.1, ?_, ?_⟩
      · intro htd
        have hgen := hw.2 d le_rfl (by omega)
        simpa [up, down, rates.birth_top] using hgen
      · intro l htl hld
        have hgen := hw.2 l hld.le (by omega)
        simpa [up, hld, down] using hgen
    exact BirthDeathHitting.downward_meanHittingTime_unique
      rates.birth rates.death d target u v
      (fun l htl hld => (rates.death_pos l (by omega) hld).ne')
      (toDownward u hu) (toDownward v hv) k htk.le hk

/-- The operational CTMC expectation is exactly the manuscript's finite
birth--death potential sum. -/
theorem meanHittingTime_eq_exactHittingFormula
    (rates : BirthDeathRates d) (ω : ℕ → ℝ)
    (hω : ∀ k, k ≤ d → 0 < ω k)
    (hDB : ∀ k, k < d →
      rates.birth k * ω k = rates.death (k + 1) * ω (k + 1))
    (target : ℕ) (htarget : target ≤ d) (hd : 0 < d) :
    ∀ k, k ≤ d → meanHittingTime rates target k =
      exactHittingFormula rates ω target k := by
  have hexact := exactHittingFormula_isMeanHittingTime rates ω hω hDB target htarget
  have hexact0 : ∀ k, k ≤ d → 0 ≤ exactHittingFormula rates ω target k :=
    fun k hk => exactHittingFormula_nonneg rates ω hω target k htarget hk
  have hmean := meanHittingTime_isMeanHittingTime rates target htarget hd
    hexact0 hexact
  exact meanHittingTime_unique rates target htarget hmean hexact

open Renewal.CollectivePotential

/-- The manuscript's collective rates form a genuine finite birth--death
CTMC whenever the physical parameters are positive. -/
noncomputable def collectiveRates (d : ℕ) (mu r a : ℝ) (m : ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 ≤ a) : BirthDeathRates d where
  birth := collectiveBirth d mu r a m
  death := collectiveDeath mu
  birth_nonneg := by
    intro k hk
    unfold collectiveBirth
    positivity
  death_nonneg := by
    intro k hk
    unfold collectiveDeath
    positivity
  birth_pos := by
    intro k hk
    unfold collectiveBirth
    have hbase : 0 < 1 + a * (k : ℝ) / (d : ℝ) := by positivity
    exact mul_pos (mul_pos (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hk) hmu) hr)
      (pow_pos hbase _)
  death_pos := by
    intro k hk0 hkd
    unfold collectiveDeath
    positivity
  birth_top := by simp [collectiveBirth]
  death_zero := by simp [collectiveDeath]

/-- Exact CTMC expectation semantics for the collective birth--death model.
The right-hand side is the two-sided potential formula from the manuscript. -/
theorem collective_meanHittingTime_eq_exact
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m target : ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 ≤ a)
    (htarget : target ≤ d) :
    ∀ k, k ≤ d →
      meanHittingTime (collectiveRates d mu r a m hmu hr ha) target k =
        exactHittingFormula (collectiveRates d mu r a m hmu hr ha)
          (BirthDeathPotential.weight
            (collectiveBirth d mu r a m) (collectiveDeath mu)) target k := by
  let rates := collectiveRates d mu r a m hmu hr ha
  let ω := BirthDeathPotential.weight
    (collectiveBirth d mu r a m) (collectiveDeath mu)
  have hω : ∀ k, k ≤ d → 0 < ω k := by
    intro k hk
    exact collective_weight_pos d mu r a m k hmu.ne' hr ha hk
  have hDB : ∀ k, k < d →
      rates.birth k * ω k = rates.death (k + 1) * ω (k + 1) := by
    intro k hk
    have h := BirthDeathPotential.detailed_balance
      (birth := collectiveBirth d mu r a m) (death := collectiveDeath mu) k
      (by unfold collectiveDeath; positivity)
    dsimp [rates, collectiveRates, ω]
    nlinarith
  exact meanHittingTime_eq_exactHittingFormula rates ω hω hDB target htarget hd

/-- The operational CTMC expectations are the exact upward and downward sums
displayed in the manuscript. -/
theorem collective_meanHittingTime_formulas
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m target i : ℕ)
    (hmu : 0 < mu) (hr : 0 < r) (ha : 0 ≤ a)
    (htarget : target ≤ d) (hi : i ≤ d) :
    (i ≤ target →
      meanHittingTime (collectiveRates d mu r a m hmu hr ha) target i =
        BirthDeathHitting.upwardHittingFormula
          (collectiveBirth d mu r a m)
          (BirthDeathPotential.weight
            (collectiveBirth d mu r a m) (collectiveDeath mu)) i target) ∧
    (target ≤ i →
      meanHittingTime (collectiveRates d mu r a m hmu hr ha) target i =
        BirthDeathHitting.downwardHittingFormula
          (collectiveDeath mu)
          (BirthDeathPotential.weight
            (collectiveBirth d mu r a m) (collectiveDeath mu)) d i target) := by
  have hsem := collective_meanHittingTime_eq_exact d hd mu r a m target
    hmu hr ha htarget i hi
  constructor
  · intro hit
    rw [hsem]
    exact exactHittingFormula_eq_upward _ _ target i hit
  · intro hti
    rw [hsem]
    exact exactHittingFormula_eq_downward_of_le _ _ target i hti

end Renewal.FiniteCTMC
