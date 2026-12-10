import Renewal.FinitePDMPClock
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# General bounded finite-mark PDMP uniformization

The hypergraph construction in `Renewal.FinitePDMP` uses the same hyperedge
both to compute an event rate and to select the coordinates reset by the
event.  Nonlinear renewal equations and their couplings require a slightly
more general finite-mark process: the rate attached to a mark and its reset
map are independent data.

This file constructs the corresponding probability kernel directly.  A
dominating rate `Λ` supplies independent exponential candidate times.  At a
candidate state `s`, mark `m` is accepted with probability `rate s m / Λ`;
the remaining mass is the idle mark.  All normalization, measurability, and
Markov-kernel claims are proved below.
-/

open scoped BigOperators ProbabilityTheory ENNReal
open Finset Set MeasureTheory ProbabilityTheory

namespace Renewal.GeneralFinitePDMP

variable {S Mark : Type*}

/-- A one-step nonnegative Lyapunov estimate iterates through every power of
the transition kernel.  This is the discrete-time semigroup estimate behind
the candidate-index contraction arguments below. -/
theorem lintegral_kernel_pow_le
    [MeasurableSpace S] (K : Kernel S S) (cost : S → ℝ≥0∞)
    (hcost : Measurable cost) (q : ℝ≥0∞)
    (hstep : ∀ state, ∫⁻ next, cost next ∂(K state) ≤ q * cost state) :
    ∀ (n : ℕ) (state : S),
      ∫⁻ next, cost next ∂((K ^ n) state) ≤ q ^ n * cost state := by
  intro n
  induction n with
  | zero =>
      intro state
      rw [pow_zero, pow_zero, one_mul]
      change (∫⁻ next, cost next ∂(Kernel.id state)) ≤ cost state
      rw [Kernel.lintegral_id' hcost]
  | succ n ih =>
      intro state
      rw [pow_succ]
      change
        (∫⁻ next, cost next ∂(((K ^ n) ∘ₖ K) state)) ≤
          q ^ (n + 1) * cost state
      rw [Kernel.lintegral_comp _ _ _ hcost]
      calc
        (∫⁻ middle, ∫⁻ next, cost next ∂((K ^ n) middle) ∂(K state)) ≤
            ∫⁻ middle, q ^ n * cost middle ∂(K state) :=
          lintegral_mono fun middle => ih middle
        _ = q ^ n * ∫⁻ middle, cost middle ∂(K state) := by
          rw [lintegral_const_mul _ hcost]
        _ ≤ q ^ n * (q * cost state) :=
          mul_le_mul_right (hstep state) (q ^ n)
        _ = q ^ (n + 1) * cost state := by
          rw [pow_succ]
          ac_rfl

/-- Probability-generating function of the Poisson candidate count.  This is
the exact algebraic conversion from a per-candidate factor `q` to the
physical-time factor `exp (r * (q - 1))`. -/
theorem integral_pow_poissonMeasure (r : NNReal) (q : ℝ) :
    ∫ n : ℕ, q ^ n ∂(poissonMeasure r) =
      Real.exp ((r : ℝ) * (q - 1)) := by
  rw [integral_poissonMeasure]
  change (∑' n : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * q ^ n) = _
  calc
    (∑' n : ℕ,
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * q ^ n) =
        ∑' n : ℕ, Real.exp (-(r : ℝ)) *
          (((r : ℝ) * q) ^ n / (n.factorial : ℝ)) := by
      congr with n
      rw [mul_pow]
      ring
    _ =
        Real.exp (-(r : ℝ)) *
          ∑' n : ℕ, (((r : ℝ) * q) ^ n / (n.factorial : ℝ)) := by
      rw [tsum_mul_left]
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * q) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * q)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
    _ = Real.exp ((r : ℝ) * (q - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A geometric candidate-index estimate transfers to an exponential bound
after mixing with a Poisson number of candidates. -/
theorem integral_le_exp_of_le_pow_poisson
    (r : NNReal) (q C : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n ≤ q ^ n * C) :
    ∫ n, f n ∂(poissonMeasure r) ≤
      Real.exp ((r : ℝ) * (q - 1)) * C := by
  have hpow0 (n : ℕ) : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hpow1 (n : ℕ) : q ^ n ≤ 1 := by
    exact pow_le_one₀ hq0 hq1
  have hfC (n : ℕ) : f n ≤ C :=
    (hf n).trans (by nlinarith [hpow0 n, hpow1 n])
  have hfInt : Integrable f (poissonMeasure r) := by
    apply Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    filter_upwards [] with n
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
    exact hfC n
  have hgeomInt : Integrable (fun n : ℕ => q ^ n * C) (poissonMeasure r) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
    filter_upwards [] with n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpow0 n) hC)]
    nlinarith [hpow0 n, hpow1 n]
  calc
    (∫ n, f n ∂(poissonMeasure r)) ≤
        ∫ n : ℕ, q ^ n * C ∂(poissonMeasure r) := by
      exact integral_mono_ae hfInt hgeomInt (ae_of_all _ hf)
    _ = (∫ n : ℕ, q ^ n ∂(poissonMeasure r)) * C := by
      rw [integral_mul_const]
    _ = Real.exp ((r : ℝ) * (q - 1)) * C := by
      rw [integral_pow_poissonMeasure]

/-- Uniformization cancellation: a per-candidate factor
`1 - δ / Λ`, mixed against the Poisson candidate count of rate `Λ`, is
exactly the continuous-time factor `exp (-δ t)`. -/
theorem poissonized_candidate_contraction
    (Λ t δ C : ℝ) (hΛ : 0 < Λ) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hδΛ : δ ≤ Λ) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n ≤ (1 - δ / Λ) ^ n * C) :
    let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
    ∫ n, f n ∂(poissonMeasure r) ≤ Real.exp (-δ * t) * C := by
  dsimp only
  let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
  have hq0 : 0 ≤ 1 - δ / Λ := by
    have : δ / Λ ≤ 1 := (div_le_one hΛ).2 hδΛ
    linarith
  have hq1 : 1 - δ / Λ ≤ 1 := by
    have : 0 ≤ δ / Λ := div_nonneg hδ hΛ.le
    linarith
  have htransfer := integral_le_exp_of_le_pow_poisson r
    (1 - δ / Λ) C hq0 hq1 hC f hf0 hf
  have hr : (r : ℝ) * (1 - δ / Λ - 1) = -δ * t := by
    change Λ * t * (1 - δ / Λ - 1) = -δ * t
    field_simp
    ring
  rw [hr] at htransfer
  exact htransfer

/-- Total intensity of a finite family of state-dependent marks. -/
def totalMarkRate [Fintype Mark] (rate : S → Mark → ℝ) (state : S) : ℝ :=
  ∑ mark, rate state mark

/-- Accepted-mark probabilities together with the rejected candidate. -/
noncomputable def markProbability [Fintype Mark]
    (rate : S → Mark → ℝ) (Λ : ℝ) (state : S) : Option Mark → ℝ
  | none => 1 - totalMarkRate rate state / Λ
  | some mark => rate state mark / Λ

theorem markProbability_nonneg_sum [Fintype Mark]
    (rate : S → Mark → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ) (state : S) :
    (∀ mark, 0 ≤ markProbability rate Λ state mark) ∧
      (∑ mark, markProbability rate Λ state mark) = 1 := by
  constructor
  · intro mark
    cases mark with
    | none =>
        exact sub_nonneg.mpr ((div_le_one hΛ).2 (hbound state))
    | some mark =>
        exact div_nonneg (hrate state mark) hΛ.le
  · rw [Fintype.sum_option]
    simp only [markProbability, totalMarkRate]
    rw [← Finset.sum_div]
    field_simp
    ring

/-- The finite accept/reject law at one Poisson candidate time. -/
noncomputable def markPMF [Fintype Mark]
    (rate : S → Mark → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (state : S) : PMF (Option Mark) :=
  PMF.ofFintype
    (fun mark => ENNReal.ofReal (markProbability rate Λ state mark))
    (by
      have hmass := markProbability_nonneg_sum rate Λ hΛ hrate hbound state
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun mark _ => hmass.1 mark), hmass.2]
      simp)

@[simp] theorem markPMF_apply [Fintype Mark]
    (rate : S → Mark → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (state : S) (mark : Option Mark) :
    markPMF rate Λ hΛ hrate hbound state mark =
      ENNReal.ofReal (markProbability rate Λ state mark) := rfl

theorem measurable_totalMarkRate [Fintype Mark] [MeasurableSpace S]
    (rate : S → Mark → ℝ) (hrate : ∀ mark, Measurable (fun state => rate state mark)) :
    Measurable (totalMarkRate rate) := by
  unfold totalMarkRate
  exact Finset.measurable_sum _ fun mark _ => hrate mark

theorem measurable_markProbability [Fintype Mark] [MeasurableSpace S]
    (rate : S → Mark → ℝ) (Λ : ℝ)
    (hrate : ∀ mark, Measurable (fun state => rate state mark))
    (mark : Option Mark) :
    Measurable (fun state => markProbability rate Λ state mark) := by
  cases mark with
  | none =>
      exact measurable_const.sub ((measurable_totalMarkRate rate hrate).div_const Λ)
  | some mark =>
      exact (hrate mark).div_const Λ

/-- The accept/reject PMF as a state-dependent Markov kernel. -/
noncomputable def markKernel [Fintype Mark] [MeasurableSpace S]
    [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]
    (rate : S → Mark → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark)) :
    Kernel S (Option Mark) where
  toFun state := (markPMF rate Λ hΛ hrate hbound state).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro mark hmark
    by_cases hm : mark ∈ s
    · simp only [Set.indicator_of_mem hm, markPMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_markProbability rate Λ hrateMeasurable mark)
    · simp [Set.indicator_of_notMem hm]

theorem markKernel_isMarkov [Fintype Mark] [MeasurableSpace S]
    [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]
    (rate : S → Mark → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark)) :
    IsMarkovKernel
      (markKernel rate Λ hΛ hrate hbound hrateMeasurable) := by
  constructor
  intro state
  change IsProbabilityMeasure
    ((markPMF rate Λ hΛ hrate hbound state).toMeasure)
  infer_instance

/-! ## Normalization without a dominating clock -/

/-- Normalize a finite family of nonnegative rates directly. At states with
zero total rate, put all mass on a declared fallback mark. -/
noncomputable def normalizedMarkProbability [Fintype Mark]
    (rate : S → Mark → ℝ) (fallback : Mark) (state : S) (mark : Mark) : ℝ :=
  letI := Classical.decEq Mark
  if 0 < totalMarkRate rate state then
    rate state mark / totalMarkRate rate state
  else if mark = fallback then 1 else 0

theorem normalizedMarkProbability_nonneg_sum [Fintype Mark]
    (rate : S → Mark → ℝ) (fallback : Mark)
    (hrate : ∀ state mark, 0 ≤ rate state mark) (state : S) :
    (∀ mark, 0 ≤ normalizedMarkProbability rate fallback state mark) ∧
      (∑ mark, normalizedMarkProbability rate fallback state mark) = 1 := by
  classical
  by_cases htotal : 0 < totalMarkRate rate state
  · constructor
    · intro mark
      simp only [normalizedMarkProbability, htotal, ↓reduceIte]
      exact div_nonneg (hrate state mark) htotal.le
    · simp only [normalizedMarkProbability, htotal, ↓reduceIte]
      rw [← Finset.sum_div, show (∑ mark, rate state mark) =
        totalMarkRate rate state by rfl]
      exact div_self htotal.ne'
  · constructor
    · intro mark
      simp only [normalizedMarkProbability, htotal, ↓reduceIte]
      split_ifs <;> positivity
    · simp only [normalizedMarkProbability, htotal, ↓reduceIte]
      simp

theorem measurable_normalizedMarkProbability [Fintype Mark]
    [MeasurableSpace S]
    (rate : S → Mark → ℝ) (fallback mark : Mark)
    (hrate : ∀ mark, Measurable (fun state => rate state mark)) :
    Measurable (fun state =>
      normalizedMarkProbability rate fallback state mark) := by
  classical
  unfold normalizedMarkProbability
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (measurable_totalMarkRate rate hrate)
  · exact (hrate mark).div (measurable_totalMarkRate rate hrate)
  · split_ifs <;> exact measurable_const

/-- Directly normalized finite-mark law, including its total zero-rate
fallback branch. -/
noncomputable def normalizedMarkPMF [Fintype Mark]
    (rate : S → Mark → ℝ) (fallback : Mark)
    (hrate : ∀ state mark, 0 ≤ rate state mark) (state : S) : PMF Mark :=
  PMF.ofFintype
    (fun mark => ENNReal.ofReal
      (normalizedMarkProbability rate fallback state mark))
    (by
      have hmass := normalizedMarkProbability_nonneg_sum rate fallback hrate state
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun mark _ => hmass.1 mark), hmass.2]
      simp)

@[simp] theorem normalizedMarkPMF_apply [Fintype Mark]
    (rate : S → Mark → ℝ) (fallback : Mark)
    (hrate : ∀ state mark, 0 ≤ rate state mark) (state : S) (mark : Mark) :
    normalizedMarkPMF rate fallback hrate state mark =
      ENNReal.ofReal (normalizedMarkProbability rate fallback state mark) := rfl

/-- The directly normalized PMF as a measurable state-dependent kernel. -/
noncomputable def normalizedMarkKernel [Fintype Mark] [MeasurableSpace S]
    [MeasurableSpace Mark] [MeasurableSingletonClass Mark]
    (rate : S → Mark → ℝ) (fallback : Mark)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark)) :
    Kernel S Mark where
  toFun state := (normalizedMarkPMF rate fallback hrate state).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro mark hmark
    by_cases hm : mark ∈ s
    · simp only [Set.indicator_of_mem hm, normalizedMarkPMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_normalizedMarkProbability rate fallback mark hrateMeasurable)
    · simp [Set.indicator_of_notMem hm]

theorem normalizedMarkKernel_isMarkov [Fintype Mark] [MeasurableSpace S]
    [MeasurableSpace Mark] [MeasurableSingletonClass Mark]
    (rate : S → Mark → ℝ) (fallback : Mark)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark)) :
    IsMarkovKernel (normalizedMarkKernel rate fallback hrate hrateMeasurable) := by
  constructor
  intro state
  change IsProbabilityMeasure
    ((normalizedMarkPMF rate fallback hrate state).toMeasure)
  infer_instance

section StateTransition

variable [Fintype Mark] [MeasurableSpace S]
  [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]

/-- An idle candidate leaves the state fixed; an accepted mark applies its
independently specified reset map. -/
def applyMark (reset : Mark → S → S) (mark : Option Mark) (state : S) : S :=
  match mark with
  | none => state
  | some accepted => reset accepted state

omit [Fintype Mark] [MeasurableSpace S] [MeasurableSpace (Option Mark)]
  [MeasurableSingletonClass (Option Mark)] in
@[simp] theorem applyMark_none (reset : Mark → S → S) (state : S) :
    applyMark reset none state = state := rfl

omit [Fintype Mark] [MeasurableSpace S] [MeasurableSpace (Option Mark)]
  [MeasurableSingletonClass (Option Mark)] in
@[simp] theorem applyMark_some (reset : Mark → S → S) (mark : Mark) (state : S) :
    applyMark reset (some mark) state = reset mark state := rfl

/-- Process the finite accept/reject mark after reaching a candidate state. -/
noncomputable def resetKernel
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (_happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1)) : Kernel S S := by
  let marks := markKernel rate Λ hΛ hrate hbound hrateMeasurable
  exact Kernel.map
    (Kernel.compProd (Kernel.id : Kernel S S)
      (Kernel.prodMkLeft S marks))
    (fun pair => applyMark reset pair.2 pair.1)

theorem resetKernel_isMarkov
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1)) :
    IsMarkovKernel
      (resetKernel rate reset Λ hΛ hrate hbound hrateMeasurable happly) := by
  let marks := markKernel rate Λ hΛ hrate hbound hrateMeasurable
  letI : IsMarkovKernel marks :=
    markKernel_isMarkov rate Λ hΛ hrate hbound hrateMeasurable
  unfold resetKernel
  exact Kernel.IsMarkovKernel.map _ happly

/-- Evolve deterministically for an independent rate-`Λ` exponential gap. -/
noncomputable def exponentialFlowKernel
    (flow : S → ℝ → S) (Λ : ℝ)
    (_hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2)) :
    Kernel S S := by
  let waits : Kernel S ℝ := Kernel.const S (expMeasure Λ)
  exact Kernel.map
    (Kernel.compProd (Kernel.id : Kernel S S)
      (Kernel.prodMkLeft S waits))
    (fun pair => flow pair.1 pair.2)

theorem exponentialFlowKernel_isMarkov
    (flow : S → ℝ → S) (Λ : ℝ) (hΛ : 0 < Λ)
    (hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2)) :
    IsMarkovKernel (exponentialFlowKernel flow Λ hflow) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  unfold exponentialFlowKernel
  exact Kernel.IsMarkovKernel.map _ hflow

/-- Explicit one-step law of the exponential-flow kernel. -/
theorem exponentialFlowKernel_apply_eq_map [MeasurableSingletonClass S]
    (flow : S → ℝ → S) (Λ : ℝ) (hΛ : 0 < Λ)
    (hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2))
    (state : S) :
    exponentialFlowKernel flow Λ hflow state =
      (expMeasure Λ).map (flow state) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  ext s hs
  unfold exponentialFlowKernel
  rw [Kernel.map_apply' _ hflow state hs]
  rw [Kernel.compProd_apply (hflow hs)]
  simp only [Kernel.id, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [Kernel.deterministic_apply]
  rw [lintegral_dirac]
  rw [Measure.map_apply (by fun_prop : Measurable (flow state)) hs]
  rfl

/-- One complete bounded finite-mark PDMP candidate step: exponential flow,
then statewise accept/reject, then the selected reset. -/
noncomputable def candidateKernel
    (rate : S → Mark → ℝ) (reset : Mark → S → S) (flow : S → ℝ → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2)) :
    Kernel S S :=
  Kernel.comp
    (resetKernel rate reset Λ hΛ hrate hbound hrateMeasurable happly)
    (exponentialFlowKernel flow Λ hflow)

theorem candidateKernel_isMarkov
    (rate : S → Mark → ℝ) (reset : Mark → S → S) (flow : S → ℝ → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2)) :
    IsMarkovKernel
      (candidateKernel rate reset flow Λ hΛ hrate hbound hrateMeasurable
        happly hflow) := by
  letI : IsMarkovKernel (exponentialFlowKernel flow Λ hflow) :=
    exponentialFlowKernel_isMarkov flow Λ hΛ hflow
  letI : IsMarkovKernel
      (resetKernel rate reset Λ hΛ hrate hbound hrateMeasurable happly) :=
    resetKernel_isMarkov rate reset Λ hΛ hrate hbound hrateMeasurable happly
  unfold candidateKernel
  infer_instance

/-- Real-valued expectation of a reward after processing the finite
accept/reject mark at a fixed candidate state. -/
noncomputable def markStepExpectation
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (state : S) (reward : S → ℝ) : ℝ :=
  (1 - totalMarkRate rate state / Λ) * reward state +
    ∑ mark, rate state mark / Λ * reward (reset mark state)

/-- At a fixed state, the reset kernel is exactly the pushforward of the
finite accept/reject PMF by the selected reset map. -/
theorem resetKernel_apply_eq_map_markPMF
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1)) (state : S) :
    resetKernel rate reset Λ hΛ hrate hbound hrateMeasurable happly state =
      (markPMF rate Λ hΛ hrate hbound state).toMeasure.map
        (fun mark => applyMark reset mark state) := by
  let marks := markKernel rate Λ hΛ hrate hbound hrateMeasurable
  letI : IsMarkovKernel marks :=
    markKernel_isMarkov rate Λ hΛ hrate hbound hrateMeasurable
  have happlyState : Measurable (fun mark => applyMark reset mark state) :=
    happly.comp (measurable_const.prodMk measurable_id)
  unfold resetKernel
  rw [Kernel.map_apply _ happly]
  ext s hs
  rw [Measure.map_apply happly hs]
  rw [Kernel.compProd_apply (hs.preimage happly)]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  rw [Measure.map_apply happlyState hs]
  rfl
  exact Kernel.measurable_kernel_prodMk_left'
    (η := Kernel.prodMkLeft S marks) (hs.preimage happly) state

/-- The integral of a measurable reward under the reset kernel is the finite
accept/reject expectation appearing in uniformization. -/
theorem integral_resetKernel_eq_markStepExpectation
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1)) (reward : S → ℝ)
    (hreward : Measurable reward) (state : S) :
    ∫ next, reward next ∂(resetKernel rate reset Λ hΛ hrate hbound
      hrateMeasurable happly state) =
        markStepExpectation rate reset Λ state reward := by
  have happlyState : Measurable (fun mark => applyMark reset mark state) :=
    happly.comp (measurable_const.prodMk measurable_id)
  rw [resetKernel_apply_eq_map_markPMF rate reset Λ hΛ hrate hbound
    hrateMeasurable happly state]
  rw [integral_map happlyState.aemeasurable hreward.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  have hprob := (markProbability_nonneg_sum rate Λ hΛ hrate hbound state).1
  simp_rw [markPMF_apply, ENNReal.toReal_ofReal (hprob _)]
  rw [Fintype.sum_option]
  simp only [markProbability, applyMark_none, applyMark_some]
  unfold markStepExpectation
  simp only [smul_eq_mul]

/-- The expected reward after one complete candidate step is the exponential
flow average of the finite mark-step expectation at the flowed state.  This is
the exact one-step resolvent identity behind the continuous-time Dynkin
formula. -/
theorem integral_candidateKernel_eq_integral_markStepExpectation
    (rate : S → Mark → ℝ) (reset : Mark → S → S) (flow : S → ℝ → S)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : S × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : S × ℝ => flow pair.1 pair.2))
    (reward : S → ℝ) (hreward : Measurable reward) (state : S)
    (hintegrable : Integrable reward
      (candidateKernel rate reset flow Λ hΛ hrate hbound hrateMeasurable
        happly hflow state)) :
    ∫ next, reward next ∂(candidateKernel rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow state) =
      ∫ flowed, markStepExpectation rate reset Λ flowed reward
        ∂(exponentialFlowKernel flow Λ hflow state) := by
  unfold candidateKernel
  rw [Kernel.integral_comp hintegrable]
  apply integral_congr_ae
  exact ae_of_all _ fun flowed =>
    integral_resetKernel_eq_markStepExpectation rate reset Λ hΛ hrate hbound
      hrateMeasurable happly reward hreward flowed

omit [MeasurableSpace S] [MeasurableSpace (Option Mark)]
  [MeasurableSingletonClass (Option Mark)] in
/-- Exact jump-generator identity for the general finite-mark
uniformization law. -/
theorem markStepExpectation_generator
    (rate : S → Mark → ℝ) (reset : Mark → S → S)
    (Λ : ℝ) (state : S) (reward : S → ℝ) (hΛ : Λ ≠ 0) :
    Λ * (markStepExpectation rate reset Λ state reward - reward state) =
      ∑ mark, rate state mark * (reward (reset mark state) - reward state) := by
  unfold markStepExpectation
  have hcancel :
      Λ * (∑ mark, rate state mark / Λ * reward (reset mark state)) =
        ∑ mark, rate state mark * reward (reset mark state) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mark hmark
    field_simp [hΛ]
  have hleft :
      Λ * ((1 - totalMarkRate rate state / Λ) * reward state +
          (∑ mark, rate state mark / Λ * reward (reset mark state)) -
            reward state) =
        Λ * (∑ mark, rate state mark / Λ * reward (reset mark state)) -
          totalMarkRate rate state * reward state := by
    field_simp [hΛ]
    ring
  rw [hleft, hcancel]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rfl

end StateTransition

section TimedTransition

variable {A : Type*} [Fintype Mark] [MeasurableSpace A]
  [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]

/-- A physical state paired with its elapsed real time. -/
abbrev TimedState (A : Type*) := A × ℝ

/-- A deterministic physical flow advances the elapsed-time coordinate by
the same candidate gap. -/
def timedFlow (flow : A → ℝ → A) (state : TimedState A) (gap : ℝ) :
    TimedState A :=
  (flow state.1 gap, state.2 + gap)

omit [MeasurableSpace A] in
@[simp] theorem timedFlow_state (flow : A → ℝ → A)
    (state : TimedState A) (gap : ℝ) :
    (timedFlow flow state gap).1 = flow state.1 gap := rfl

omit [MeasurableSpace A] in
@[simp] theorem timedFlow_time (flow : A → ℝ → A)
    (state : TimedState A) (gap : ℝ) :
    (timedFlow flow state gap).2 = state.2 + gap := rfl

theorem measurable_timedFlow (flow : A → ℝ → A)
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2)) :
    Measurable (fun pair : TimedState A × ℝ =>
      timedFlow flow pair.1 pair.2) := by
  exact
    (hflow.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)

/-- Accepted marks reset only the physical state and leave elapsed time
unchanged. -/
def timedReset (reset : Mark → A → A) (mark : Mark)
    (state : TimedState A) : TimedState A :=
  (reset mark state.1, state.2)

omit [Fintype Mark] [MeasurableSpace A] [MeasurableSpace (Option Mark)]
  [MeasurableSingletonClass (Option Mark)] in
@[simp] theorem timedReset_time (reset : Mark → A → A) (mark : Mark)
    (state : TimedState A) :
    (timedReset reset mark state).2 = state.2 := rfl

omit [Fintype Mark] [MeasurableSingletonClass (Option Mark)] in
theorem measurable_timedApplyMark (reset : Mark → A → A)
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1)) :
    Measurable (fun pair : TimedState A × Option Mark =>
      applyMark (timedReset reset) pair.2 pair.1) := by
  have h : Measurable (fun pair : TimedState A × Option Mark =>
      (applyMark reset pair.2 pair.1.1, pair.1.2)) :=
    (happly.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  convert h using 1
  funext pair
  cases pair.2 <;> rfl

/-- The bounded candidate transition on physical-state/time pairs.  Rates
may depend on both the physical state and the current elapsed time. -/
noncomputable def timedCandidateKernel
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2)) :
    Kernel (TimedState A) (TimedState A) :=
  candidateKernel rate (timedReset reset) (timedFlow flow) Λ hΛ hrate hbound
    hrateMeasurable (measurable_timedApplyMark reset happly)
    (measurable_timedFlow flow hflow)

/-- Timed form of the exact one-candidate resolvent identity. -/
theorem integral_timedCandidateKernel_eq_integral_markStepExpectation
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (reward : TimedState A → ℝ) (hreward : Measurable reward)
    (state : TimedState A)
    (hintegrable : Integrable reward
      (timedCandidateKernel rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow state)) :
    ∫ next, reward next ∂(timedCandidateKernel rate reset flow Λ hΛ hrate
      hbound hrateMeasurable happly hflow state) =
      ∫ flowed, markStepExpectation rate (timedReset reset) Λ flowed reward
        ∂(exponentialFlowKernel (timedFlow flow) Λ
          (measurable_timedFlow flow hflow) state) := by
  exact integral_candidateKernel_eq_integral_markStepExpectation rate
    (timedReset reset) (timedFlow flow) Λ hΛ hrate hbound hrateMeasurable
    (measurable_timedApplyMark reset happly) (measurable_timedFlow flow hflow)
    reward hreward state hintegrable

theorem timedCandidateKernel_isMarkov
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2)) :
    IsMarkovKernel
      (timedCandidateKernel rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow) := by
  unfold timedCandidateKernel
  exact candidateKernel_isMarkov rate (timedReset reset) (timedFlow flow) Λ hΛ
    hrate hbound hrateMeasurable (measurable_timedApplyMark reset happly)
    (measurable_timedFlow flow hflow)

/-- Processing an accept/reject mark preserves the physical timestamp
exactly, independently of the state-dependent mark probabilities. -/
theorem timedResetKernel_time_map
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1)) (state : TimedState A) :
    (resetKernel rate (timedReset reset) Λ hΛ hrate hbound hrateMeasurable
      (measurable_timedApplyMark reset happly) state).map Prod.snd =
        Measure.dirac state.2 := by
  let marks := markKernel rate Λ hΛ hrate hbound hrateMeasurable
  letI : IsMarkovKernel marks :=
    markKernel_isMarkov rate Λ hΛ hrate hbound hrateMeasurable
  let paired := Kernel.compProd
    (Kernel.id : Kernel (TimedState A) (TimedState A))
    (Kernel.prodMkLeft (TimedState A) marks)
  have htimed := measurable_timedApplyMark reset happly
  unfold resetKernel
  rw [Kernel.map_apply _ htimed]
  rw [Measure.map_map measurable_snd htimed]
  have hfun :
      Prod.snd ∘ (fun pair : TimedState A × Option Mark =>
        applyMark (timedReset reset) pair.2 pair.1) =
      Prod.snd ∘ Prod.fst := by
    funext pair
    rcases pair with ⟨⟨physical, time⟩, mark⟩
    cases mark <;> rfl
  rw [hfun, ← Measure.map_map measurable_snd measurable_fst]
  change ((Kernel.fst paired) state).map Prod.snd = Measure.dirac state.2
  rw [show Kernel.fst paired = (Kernel.id : Kernel (TimedState A) (TimedState A)) by
    dsimp [paired]
    exact Kernel.fst_compProd _ _]
  rw [Kernel.id_apply, Measure.map_dirac' measurable_snd state]

/-- Exact timestamp marginal of the deterministic-flow part: the new time is
the old time plus an independent rate-`Λ` exponential gap. -/
theorem exponentialTimedFlowKernel_time_map
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (state : TimedState A) :
    (exponentialFlowKernel (timedFlow flow) Λ
      (measurable_timedFlow flow hflow) state).map Prod.snd =
        (expMeasure Λ).map (fun gap => state.2 + gap) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let htimed := measurable_timedFlow flow hflow
  unfold exponentialFlowKernel
  rw [Kernel.map_apply _ htimed]
  rw [Measure.map_map measurable_snd htimed]
  ext s hs
  have hadd : Measurable (fun gap : ℝ => state.2 + gap) :=
    measurable_const.add measurable_id
  rw [Measure.map_apply (measurable_snd.comp htimed) hs]
  rw [Measure.map_apply hadd hs]
  have hpre : MeasurableSet
      ((Prod.snd ∘ fun pair : TimedState A × ℝ =>
        timedFlow flow pair.1 pair.2) ⁻¹' s) :=
    hs.preimage (measurable_snd.comp htimed)
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (TimedState A)
        (Kernel.const (TimedState A) (expMeasure Λ))) hpre state

/-- Exact one-candidate timestamp marginal for the full finite-mark process.
The state-dependent accept/reject decision and reset do not alter its
independent exponential clock. -/
theorem timedCandidateKernel_time_map
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (state : TimedState A) :
    (timedCandidateKernel rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow state).map Prod.snd =
        (expMeasure Λ).map (fun gap => state.2 + gap) := by
  let flowK := exponentialFlowKernel (timedFlow flow) Λ
    (measurable_timedFlow flow hflow)
  let resetK := resetKernel rate (timedReset reset) Λ hΛ hrate hbound
    hrateMeasurable (measurable_timedApplyMark reset happly)
  letI : IsMarkovKernel flowK := exponentialFlowKernel_isMarkov
    (timedFlow flow) Λ hΛ (measurable_timedFlow flow hflow)
  letI : IsMarkovKernel resetK := resetKernel_isMarkov rate
    (timedReset reset) Λ hΛ hrate hbound hrateMeasurable
    (measurable_timedApplyMark reset happly)
  change ((flowK state).bind resetK).map Prod.snd =
    (expMeasure Λ).map (fun gap => state.2 + gap)
  calc
    ((flowK state).bind resetK).map Prod.snd = (flowK state).map Prod.snd :=
      FinitePDMP.map_bind_eq_map_of_kernel_map_eq_dirac
        (flowK state) resetK Prod.snd Prod.snd measurable_snd measurable_snd
        (timedResetKernel_time_map rate reset Λ hΛ hrate hbound
          hrateMeasurable happly)
    _ = (expMeasure Λ).map (fun gap => state.2 + gap) :=
      exponentialTimedFlowKernel_time_map flow Λ hΛ hflow state

/-- Ionescu--Tulcea law of the complete timed candidate chain. -/
noncomputable def timedTrajectoryMeasure
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : TimedState A) : Measure (ℕ → TimedState A) := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  exact FinitePDMP.homogeneousTrajectoryMeasure K initial

theorem timedTrajectoryMeasure_isProbability
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : TimedState A) :
    IsProbabilityMeasure
      (timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow initial) := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  unfold timedTrajectoryMeasure
  exact FinitePDMP.homogeneousTrajectoryMeasure_isProbability K initial

/-- Infinite timed candidate trajectory started from an arbitrary timed-state
probability law. -/
noncomputable def timedTrajectoryMeasureFrom
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : Measure (TimedState A)) : Measure (ℕ → TimedState A) := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  exact FinitePDMP.homogeneousTrajectoryMeasureFrom K initial

theorem timedTrajectoryMeasureFrom_isProbability
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial] :
    IsProbabilityMeasure (timedTrajectoryMeasureFrom rate reset flow Λ hΛ hrate
      hbound hrateMeasurable happly hflow initial) := by
  unfold timedTrajectoryMeasureFrom
  infer_instance

/-- The zeroth coordinate of a trajectory with a distributed initial state
has exactly the supplied initial law. -/
theorem timedTrajectoryMeasureFrom_map_zero
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : Measure (TimedState A)) :
    (timedTrajectoryMeasureFrom rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow initial).map (fun path => path 0) = initial := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  simpa [timedTrajectoryMeasureFrom, K] using
    (FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initial)

/-- Every complete finite-mark candidate transition strictly increases the
physical timestamp almost surely. -/
theorem ae_timedCandidateKernel_time_gt
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (state : TimedState A) :
    ∀ᵐ next ∂timedCandidateKernel rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow state,
      state.2 < next.2 := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  have htime := timedCandidateKernel_time_map rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow state
  apply (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_Ioi : MeasurableSet (Set.Ioi state.2))).1
  change ∀ᵐ time ∂(K state).map Prod.snd, state.2 < time
  rw [htime]
  apply (ae_map_iff (μ := expMeasure Λ)
    ((by fun_prop : Measurable (fun gap : ℝ => state.2 + gap)).aemeasurable)
    (measurableSet_Ioi : MeasurableSet (Set.Ioi state.2))).2
  simpa only [Set.mem_Ioi, lt_add_iff_pos_right] using
    (FinitePDMP.ae_expMeasure_pos Λ hΛ)

/-- Inter-candidate physical-time gap read from a timed trajectory. -/
def timedTrajectoryGap (path : ℕ → TimedState A) (n : ℕ) : ℝ :=
  (path (n + 1)).2 - (path n).2

theorem measurable_timedTrajectoryGap (n : ℕ) :
    Measurable (fun path : ℕ → TimedState A => timedTrajectoryGap path n) := by
  unfold timedTrajectoryGap
  fun_prop

/-- Every complete candidate transition has an exponential gap independent
of its incoming state. -/
theorem timedCandidateKernel_gap_map
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (state : TimedState A) :
    (timedCandidateKernel rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow state).map
        (fun next => next.2 - state.2) = expMeasure Λ := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  have htime := timedCandidateKernel_time_map rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow state
  calc
    (K state).map (fun next => next.2 - state.2) =
        ((K state).map Prod.snd).map (fun time => time - state.2) := by
      rw [Measure.map_map]
      · rfl
      · fun_prop
      · fun_prop
    _ = ((expMeasure Λ).map (fun gap => state.2 + gap)).map
        (fun time => time - state.2) := by rw [htime]
    _ = (expMeasure Λ).map id := by
      rw [Measure.map_map]
      · congr 1
        funext gap
        simp
      · fun_prop
      · fun_prop
    _ = expMeasure Λ := Measure.map_id

/-- The entire gap process of the finite-mark trajectory has the canonical
independent product exponential law. -/
theorem timedTrajectoryMeasure_gap_law
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : TimedState A) :
    (timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow initial).map
        (fun path n => timedTrajectoryGap path n) =
      Measure.infinitePi (fun _ : ℕ => expMeasure Λ) := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  change (FinitePDMP.homogeneousTrajectoryMeasure K initial).map
      (fun path n => timedTrajectoryGap path n) = _
  simpa [timedTrajectoryGap, FinitePDMP.transitionObservable] using
    (FinitePDMP.homogeneousTrajectoryMeasure_transition_law K initial
      (fun state next : TimedState A => next.2 - state.2)
      (by fun_prop) (expMeasure Λ)
      (timedCandidateKernel_gap_map rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow))

/-- The complete gap process has the same iid exponential product law when
the timed initial state is sampled from an arbitrary probability measure. -/
theorem timedTrajectoryMeasureFrom_gap_law
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial] :
    (timedTrajectoryMeasureFrom rate reset flow Λ hΛ hrate hbound
      hrateMeasurable happly hflow initial).map
        (fun path n => timedTrajectoryGap path n) =
      Measure.infinitePi (fun _ : ℕ => expMeasure Λ) := by
  let K := timedCandidateKernel rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate reset flow Λ hΛ
    hrate hbound hrateMeasurable happly hflow
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  change (FinitePDMP.homogeneousTrajectoryMeasureFrom K initial).map
      (fun path n => timedTrajectoryGap path n) = _
  simpa [timedTrajectoryGap, FinitePDMP.transitionObservable] using
    (FinitePDMP.homogeneousTrajectoryMeasureFrom_transition_law K initial
      (fun state next : TimedState A => next.2 - state.2)
      (by fun_prop) (expMeasure Λ)
      (timedCandidateKernel_gap_map rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow))

omit [MeasurableSpace A] in
theorem candidateTime_timedTrajectoryGap
    (path : ℕ → TimedState A) (n : ℕ) :
    FinitePDMP.candidateTime (timedTrajectoryGap path) n =
      (path n).2 - (path 0).2 := by
  induction n with
  | zero => simp [FinitePDMP.candidateTime]
  | succ n ih =>
      rw [FinitePDMP.candidateTime_succ, ih]
      simp only [timedTrajectoryGap]
      ring

/-- The entire timestamp sequence of a finite-mark trajectory is strictly
increasing almost surely. -/
theorem ae_timedTrajectoryMeasure_time_strictMono
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : TimedState A) :
    ∀ᵐ path ∂timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow initial,
      StrictMono (fun n => (path n).2) := by
  let μ := timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow initial
  have hgapLaw := timedTrajectoryMeasure_gap_law rate reset flow Λ hΛ hrate
    hbound hrateMeasurable happly hflow initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n => measurable_timedTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n)
      μ (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving μ
  have hclock := hq.ae (FinitePDMP.ae_exponential_candidateTime_strictMono Λ hΛ)
  filter_upwards [hclock] with path hstrict
  intro i j hij
  have hlt := hstrict hij
  rw [candidateTime_timedTrajectoryGap path i,
    candidateTime_timedTrajectoryGap path j] at hlt
  linarith

/-- Candidate indices at or before a fixed physical time. -/
def timedCandidateIndicesUpTo (path : ℕ → TimedState A) (T : ℝ) : Set ℕ :=
  {n | (path n).2 ≤ T}

/-- The constructed finite-mark process is non-explosive: its candidate
timestamps are locally finite on every bounded real-time interval. -/
theorem ae_timedTrajectoryMeasure_nonexplosive
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : TimedState A) :
    ∀ᵐ path ∂timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow initial,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
  let μ := timedTrajectoryMeasure rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow initial
  have hgapLaw := timedTrajectoryMeasure_gap_law rate reset flow Λ hΛ hrate
    hbound hrateMeasurable happly hflow initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n => measurable_timedTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n)
      μ (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving μ
  have hfinite := hq.ae (FinitePDMP.ae_exponential_candidates_nonexplosive Λ hΛ)
  filter_upwards [hfinite] with path hpath
  intro T
  have hset : timedCandidateIndicesUpTo path T =
      FinitePDMP.candidateIndicesUpTo (timedTrajectoryGap path)
        (T - (path 0).2) := by
    ext n
    simp only [timedCandidateIndicesUpTo, FinitePDMP.candidateIndicesUpTo,
      Set.mem_setOf_eq]
    rw [candidateTime_timedTrajectoryGap]
    exact (sub_le_sub_iff_right (path 0).2).symm
  rw [hset]
  exact hpath (T - (path 0).2)

/-- Distributed initial states do not alter non-explosion: the complete
candidate timestamps are locally finite on every bounded physical-time
interval almost surely. -/
theorem ae_timedTrajectoryMeasureFrom_nonexplosive
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Λ : ℝ) (hΛ : 0 < Λ)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Λ)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (initial : Measure (TimedState A)) [IsProbabilityMeasure initial] :
    ∀ᵐ path ∂timedTrajectoryMeasureFrom rate reset flow Λ hΛ hrate hbound
        hrateMeasurable happly hflow initial,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
  let μ := timedTrajectoryMeasureFrom rate reset flow Λ hΛ hrate hbound
    hrateMeasurable happly hflow initial
  have hgapLaw := timedTrajectoryMeasureFrom_gap_law rate reset flow Λ hΛ hrate
    hbound hrateMeasurable happly hflow initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n => measurable_timedTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedState A => fun n => timedTrajectoryGap path n)
      μ (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving μ
  have hfinite := hq.ae (FinitePDMP.ae_exponential_candidates_nonexplosive Λ hΛ)
  filter_upwards [hfinite] with path hpath
  intro T
  have hset : timedCandidateIndicesUpTo path T =
      FinitePDMP.candidateIndicesUpTo (timedTrajectoryGap path)
        (T - (path 0).2) := by
    ext n
    simp only [timedCandidateIndicesUpTo, FinitePDMP.candidateIndicesUpTo,
      Set.mem_setOf_eq]
    rw [candidateTime_timedTrajectoryGap]
    exact (sub_le_sub_iff_right (path 0).2).symm
  rw [hset]
  exact hpath (T - (path 0).2)

end TimedTransition

end Renewal.GeneralFinitePDMP
