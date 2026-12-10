import Mathlib

/-!
# Obstructions to exact finite age-profile lumping

This module isolates the finite logical core of the manuscript's claim that
cell masses are not an autonomous state when transport boundary fluxes or
within-cell reset averages retain hidden profile information.
-/

namespace Renewal
namespace ProfileObstruction

/-- A projected mass vector is autonomous when one deterministic drift map
of that vector reproduces the full-state drift for every state. -/
def IsAutonomousProjection {State Cell : Type*}
    (mass drift : State → Cell → ℝ) : Prop :=
  ∃ generator : (Cell → ℝ) → Cell → ℝ,
    ∀ state, drift state = generator (mass state)

/-- Exact autonomy forces any two full states with the same projected masses
to have the same projected instantaneous drift. -/
theorem autonomousProjection_forces_equal_drift
    {State Cell : Type*} (mass drift : State → Cell → ℝ)
    (hautonomous : IsAutonomousProjection mass drift)
    {first second : State} (hmass : mass first = mass second) :
    drift first = drift second := by
  obtain ⟨generator, hgenerator⟩ := hautonomous
  rw [hgenerator first, hgenerator second, hmass]

/-- A hidden transport boundary flux prevents exact finite-cell autonomy
when the reset contribution is unchanged. -/
theorem boundaryFlux_prevents_autonomous_projection
    {State Cell : Type*} (mass boundaryFlux resetContribution :
      State → Cell → ℝ)
    {first second : State} (hmass : mass first = mass second)
    (hreset : resetContribution first = resetContribution second)
    (cell : Cell)
    (hboundary : boundaryFlux first cell ≠ boundaryFlux second cell) :
    ¬ IsAutonomousProjection mass
      (fun state cell ↦ -boundaryFlux state cell + resetContribution state cell) := by
  intro hautonomous
  have hdrift := autonomousProjection_forces_equal_drift mass
    (fun state cell ↦ -boundaryFlux state cell + resetContribution state cell)
    hautonomous hmass
  have hcell := congrFun hdrift cell
  have hresetCell := congrFun hreset cell
  apply hboundary
  linarith

/-- A hidden within-cell reset average prevents exact finite-cell autonomy
when the transport contribution is unchanged. -/
theorem resetAverage_prevents_autonomous_projection
    {State Cell : Type*} (mass transportFlux resetContribution :
      State → Cell → ℝ)
    {first second : State} (hmass : mass first = mass second)
    (htransport : transportFlux first = transportFlux second)
    (cell : Cell)
    (hreset : resetContribution first cell ≠ resetContribution second cell) :
    ¬ IsAutonomousProjection mass
      (fun state cell ↦ transportFlux state cell + resetContribution state cell) := by
  intro hautonomous
  have hdrift := autonomousProjection_forces_equal_drift mass
    (fun state cell ↦ transportFlux state cell + resetContribution state cell)
    hautonomous hmass
  have hcell := congrFun hdrift cell
  have htransportCell := congrFun htransport cell
  apply hreset
  linarith

/-- Scalar young-mass specialization of the boundary-flux obstruction.  It
is the exact algebra of `xdot = -p(a*-) + oldResetFlux`. -/
theorem youngMass_boundaryValue_prevents_autonomy
    {State : Type*} (youngMass boundaryValue oldResetFlux : State → ℝ)
    {first second : State} (hmass : youngMass first = youngMass second)
    (hreset : oldResetFlux first = oldResetFlux second)
    (hboundary : boundaryValue first ≠ boundaryValue second) :
    ¬ ∃ generator : ℝ → ℝ, ∀ state,
      -boundaryValue state + oldResetFlux state = generator (youngMass state) := by
  rintro ⟨generator, hgenerator⟩
  have hfirst := hgenerator first
  have hsecond := hgenerator second
  apply hboundary
  rw [hmass] at hfirst
  rw [hreset] at hfirst
  linarith

/-! ## One-moment profile obstruction -/

/-- If two laws have the same proposed reduced coordinate but different
second momentum derivatives at the origin, then their Hamiltonians cannot
agree locally with one function of that coordinate and the momentum.  This
is the calculus bridge from a finite profile witness to failure of exact
one-moment Hamiltonian closure. -/
theorem secondDerivative_obstructs_mean_only_closure
    {Law : Type*} (mean secondDerivative : Law → ℝ)
    (hamiltonian : Law → ℝ → ℝ)
    {first secondLaw : Law}
    (hmean : mean first = mean secondLaw)
    (hsecondNe : secondDerivative first ≠ secondDerivative secondLaw)
    (hsecond : ∀ law,
      HasDerivAt (deriv (hamiltonian law)) (secondDerivative law) 0) :
    ¬ ∃ reducedHamiltonian : ℝ → ℝ → ℝ, ∃ ε > 0,
      ∀ law θ, |θ| < ε →
        hamiltonian law θ = reducedHamiltonian (mean law) θ := by
  rintro ⟨reducedHamiltonian, ε, hε, hclosure⟩
  have hfunctions : hamiltonian first =ᶠ[nhds 0] hamiltonian secondLaw := by
    filter_upwards [Metric.ball_mem_nhds 0 hε] with θ hθ
    have hθ' : |θ| < ε := by
      simpa [Real.dist_0_eq_abs] using hθ
    calc
      hamiltonian first θ = reducedHamiltonian (mean first) θ :=
        hclosure first θ hθ'
      _ = reducedHamiltonian (mean secondLaw) θ := by rw [hmean]
      _ = hamiltonian secondLaw θ := (hclosure secondLaw θ hθ').symm
  have hsecondAtFirst :
      HasDerivAt (deriv (hamiltonian first))
        (secondDerivative secondLaw) 0 :=
    (hsecond secondLaw).congr_of_eventuallyEq hfunctions.deriv
  exact hsecondNe ((hsecond first).unique hsecondAtFirst)

/-- Cubic profile observable appearing in the second momentum derivative of
the hazard-moment Hamiltonian. -/
def profileCubic (hazardAtZero x : ℝ) : ℝ :=
  x * (hazardAtZero - x) ^ 2

/-- Exponential reset channel contributed by a profile point with hazard
value `x` to the hazard-moment Hamiltonian. -/
noncomputable def resetChannel (hazardAtZero x θ : ℝ) : ℝ :=
  x * (Real.exp (θ * (hazardAtZero - x)) - 1)

/-- First momentum derivative of one exponential reset channel. -/
theorem resetChannel_hasDerivAt (hazardAtZero x θ : ℝ) :
    HasDerivAt (resetChannel hazardAtZero x)
      (x * (Real.exp (θ * (hazardAtZero - x)) *
        (hazardAtZero - x))) θ := by
  unfold resetChannel
  convert (((Real.hasDerivAt_exp (θ * (hazardAtZero - x))).comp θ
    ((hasDerivAt_id θ).mul_const (hazardAtZero - x))).sub_const 1).const_mul x
    using 1
  all_goals ring

/-- The second momentum derivative at zero of one exponential reset channel
is exactly the cubic profile observable used in the manuscript. -/
theorem resetChannel_secondDerivative (hazardAtZero x : ℝ) :
    HasDerivAt (deriv (resetChannel hazardAtZero x))
      (profileCubic hazardAtZero x) 0 := by
  have hderiv : deriv (resetChannel hazardAtZero x) =
      fun θ ↦ x * (Real.exp (θ * (hazardAtZero - x)) *
        (hazardAtZero - x)) := by
    funext θ
    exact (resetChannel_hasDerivAt hazardAtZero x θ).deriv
  rw [hderiv]
  have hexp := (Real.hasDerivAt_exp (0 * (hazardAtZero - x))).comp 0
    ((hasDerivAt_id 0).mul_const (hazardAtZero - x))
  simpa only [Function.comp_apply, id_eq, zero_mul, Real.exp_zero, one_mul,
    profileCubic, pow_two, mul_assoc] using
      (hexp.mul_const (hazardAtZero - x)).const_mul x

/-- Third-order Taylor control for one reset channel, in the exact
asymptotic notation used by the manuscript's profile-dispersion expansion. -/
theorem resetChannel_quadratic_remainder_isBigO
    (hazardAtZero x : ℝ) :
    (fun θ ↦ resetChannel hazardAtZero x θ -
      (θ * x * (hazardAtZero - x) +
        θ ^ 2 / 2 * profileCubic hazardAtZero x)) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have htend : Filter.Tendsto
      (fun θ : ℝ ↦ θ * (hazardAtZero - x)) (nhds 0) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((hasDerivAt_id (0 : ℝ)).continuousAt.mul_const
        (hazardAtZero - x)).tendsto
  have hexp := (Real.exp_sub_sum_range_isBigO_pow 3).comp_tendsto htend
  have hscaled := hexp.const_mul_left x
  have hpower :
      (fun θ : ℝ ↦ (θ * (hazardAtZero - x)) ^ 3) =O[nhds 0]
        (fun θ : ℝ ↦ θ ^ 3) := by
    convert ((Asymptotics.isBigO_refl (fun θ : ℝ ↦ θ ^ 3) (nhds 0)).const_mul_left
      ((hazardAtZero - x) ^ 3)) using 1
    funext θ
    ring
  have h := hscaled.trans hpower
  convert h using 1
  · funext θ
    norm_num [resetChannel, profileCubic, Finset.sum_range_succ]
    ring

/-- Uniform explicit version of the reset-channel Taylor estimate.  This is
the domination estimate needed to pass the finite-profile expansion through
an arbitrary finite measure. -/
theorem abs_resetChannel_quadratic_remainder_le
    (hazardAtZero x θ bound rangeBound : ℝ)
    (hbound : |x| ≤ bound)
    (hrange : |hazardAtZero - x| ≤ rangeBound)
    (hsmall : |θ| * rangeBound ≤ 1) :
    |resetChannel hazardAtZero x θ -
      (θ * x * (hazardAtZero - x) +
        θ ^ 2 / 2 * profileCubic hazardAtZero x)| ≤
      bound * (rangeBound ^ 3 * |θ| ^ 3 * (2 / 9 : ℝ)) := by
  have hrangeNonneg : 0 ≤ rangeBound :=
    (abs_nonneg (hazardAtZero - x)).trans hrange
  have hboundNonneg : 0 ≤ bound := (abs_nonneg x).trans hbound
  have hθNonneg : 0 ≤ |θ| := abs_nonneg θ
  have harg : |θ * (hazardAtZero - x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hrange hθNonneg).trans hsmall
  have hexp := Real.exp_bound (n := 3) harg (by norm_num)
  have hexp' :
      |Real.exp (θ * (hazardAtZero - x)) -
        (1 + θ * (hazardAtZero - x) +
          (θ * (hazardAtZero - x)) ^ 2 / 2)| ≤
        |θ * (hazardAtZero - x)| ^ 3 * (2 / 9 : ℝ) := by
    convert hexp using 1 <;>
      norm_num [Finset.sum_range_succ]
  have hfactor :
      |θ * (hazardAtZero - x)| ^ 3 ≤
        (|θ| * rangeBound) ^ 3 := by
    gcongr
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hrange hθNonneg
  rw [show resetChannel hazardAtZero x θ -
      (θ * x * (hazardAtZero - x) +
        θ ^ 2 / 2 * profileCubic hazardAtZero x) =
      x * (Real.exp (θ * (hazardAtZero - x)) -
        (1 + θ * (hazardAtZero - x) +
          (θ * (hazardAtZero - x)) ^ 2 / 2)) by
      simp only [resetChannel, profileCubic]
      ring]
  rw [abs_mul]
  calc
    |x| * |Real.exp (θ * (hazardAtZero - x)) -
        (1 + θ * (hazardAtZero - x) +
          (θ * (hazardAtZero - x)) ^ 2 / 2)| ≤
        bound * (|θ * (hazardAtZero - x)| ^ 3 * (2 / 9 : ℝ)) := by
      gcongr
    _ ≤ bound * ((|θ| * rangeBound) ^ 3 * (2 / 9 : ℝ)) := by
      gcongr
    _ = bound * (rangeBound ^ 3 * |θ| ^ 3 * (2 / 9 : ℝ)) := by
      ring

/-- Uniform Taylor control passes through every finite measure.  This is the
measure-theoretic dominated-remainder step absent from the finite-law
expansion. -/
theorem integral_resetChannel_quadratic_remainder_isBigO
    {Age : Type*} [MeasurableSpace Age] (μ : MeasureTheory.Measure Age)
    (hazard : Age → ℝ)
    (hazardAtZero bound rangeBound : ℝ)
    (hμ : μ Set.univ < ⊤)
    (hrangeNonneg : 0 ≤ rangeBound)
    (hbound : ∀ age, |hazard age| ≤ bound)
    (hrange : ∀ age, |hazardAtZero - hazard age| ≤ rangeBound) :
    (fun θ ↦ ∫ age,
      (resetChannel hazardAtZero (hazard age) θ -
        (θ * hazard age * (hazardAtZero - hazard age) +
          θ ^ 2 / 2 * profileCubic hazardAtZero (hazard age))) ∂μ) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  let coefficient := bound * rangeBound ^ 3 * (2 / 9 : ℝ)
  have huniform :
      (fun pair : Age × ℝ ↦
        resetChannel hazardAtZero (hazard pair.1) pair.2 -
          (pair.2 * hazard pair.1 * (hazardAtZero - hazard pair.1) +
            pair.2 ^ 2 / 2 * profileCubic hazardAtZero (hazard pair.1))) =O[
          Filter.principal Set.univ ×ˢ nhds 0]
        ((fun θ : ℝ ↦ θ ^ 3) ∘ Prod.snd) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨coefficient, ?_⟩
    rw [Filter.eventually_prod_iff]
    refine ⟨fun _ ↦ True, Filter.Eventually.of_forall (fun _ ↦ trivial),
      fun θ : ℝ ↦ |θ| < 1 / (rangeBound + 1), ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity :
          0 < 1 / (rangeBound + 1))] with θ hθ
      simpa [Real.dist_eq] using hθ
    · intro age _ θ hθ
      have hden : 0 < rangeBound + 1 := by linarith
      have hscaled : |θ| * (rangeBound + 1) < 1 :=
        (lt_div_iff₀ hden).mp hθ
      have hsmall : |θ| * rangeBound ≤ 1 := by
        nlinarith [abs_nonneg θ]
      have hpoint := abs_resetChannel_quadratic_remainder_le
        hazardAtZero (hazard age) θ bound rangeBound
        (hbound age) (hrange age) hsmall
      simp only [Real.norm_eq_abs, abs_pow, Function.comp_apply]
      dsimp [coefficient]
      convert hpoint using 1
      all_goals ring
  simpa only [MeasureTheory.setIntegral_univ] using
    (huniform.set_integral_isBigO (μ := μ) MeasurableSet.univ
      hμ)

/-! ## Measure-valued profile expansion -/

/-- Mean hazard under a finite age-profile measure. -/
noncomputable def measureProfileMean
    {Age : Type*} [MeasurableSpace Age]
    (μ : MeasureTheory.Measure Age) (hazard : Age → ℝ) : ℝ :=
  ∫ age, hazard age ∂μ

/-- Cubic hidden-profile moment under a finite age-profile measure. -/
noncomputable def measureProfileMoment
    {Age : Type*} [MeasurableSpace Age]
    (μ : MeasureTheory.Measure Age) (hazard : Age → ℝ)
    (hazardAtZero : ℝ) : ℝ :=
  ∫ age, profileCubic hazardAtZero (hazard age) ∂μ

/-- Measure-valued hazard-moment Hamiltonian with an arbitrary term linear
in momentum (the transport contribution in the manuscript). -/
noncomputable def measureProfileHamiltonian
    {Age : Type*} [MeasurableSpace Age]
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : MeasureTheory.Measure Age → ℝ)
    (hazard : Age → ℝ) (μ : MeasureTheory.Measure Age) (θ : ℝ) : ℝ :=
  θ * linearDrift μ + feedback (measureProfileMean μ hazard) *
    ∫ age, resetChannel hazardAtZero (hazard age) θ ∂μ

/-- Complete first-order coefficient in the measure-valued profile
Hamiltonian expansion. -/
noncomputable def measureProfileFirstCoefficient
    {Age : Type*} [MeasurableSpace Age]
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : MeasureTheory.Measure Age → ℝ)
    (hazard : Age → ℝ) (μ : MeasureTheory.Measure Age) : ℝ :=
  linearDrift μ + feedback (measureProfileMean μ hazard) *
    ∫ age, hazard age * (hazardAtZero - hazard age) ∂μ

/-- Quadratic small-momentum expansion for one bounded finite measure.  The
integrability hypotheses are the exact Bochner side conditions used to move
the polynomial terms through the integral; bounded measurable hazards under
a finite measure supply them automatically. -/
theorem measureProfileHamiltonian_quadratic_remainder_isBigO
    {Age : Type*} [MeasurableSpace Age]
    (μ : MeasureTheory.Measure Age) (hazard : Age → ℝ)
    (hazardAtZero bound rangeBound : ℝ)
    (feedback : ℝ → ℝ) (linearDrift : MeasureTheory.Measure Age → ℝ)
    (hμ : μ Set.univ < ⊤) (hrangeNonneg : 0 ≤ rangeBound)
    (hbound : ∀ age, |hazard age| ≤ bound)
    (hrange : ∀ age, |hazardAtZero - hazard age| ≤ rangeBound)
    (hresetIntegrable : ∀ θ,
      MeasureTheory.Integrable
        (fun age ↦ resetChannel hazardAtZero (hazard age) θ) μ)
    (hlinearIntegrable : MeasureTheory.Integrable
      (fun age ↦ hazard age * (hazardAtZero - hazard age)) μ)
    (hcubicIntegrable : MeasureTheory.Integrable
      (fun age ↦ profileCubic hazardAtZero (hazard age)) μ) :
    (fun θ ↦
      measureProfileHamiltonian hazardAtZero feedback linearDrift hazard μ θ -
        (θ * measureProfileFirstCoefficient
            hazardAtZero feedback linearDrift hazard μ +
          θ ^ 2 / 2 * feedback (measureProfileMean μ hazard) *
            measureProfileMoment μ hazard hazardAtZero)) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hremainder := integral_resetChannel_quadratic_remainder_isBigO
    μ hazard hazardAtZero bound rangeBound hμ hrangeNonneg hbound hrange
  have h := hremainder.const_mul_left (feedback (measureProfileMean μ hazard))
  convert h using 1
  funext θ
  have hlinearθ : MeasureTheory.Integrable
      (fun age ↦ θ * (hazard age * (hazardAtZero - hazard age))) μ :=
    hlinearIntegrable.const_mul θ
  have hcubicθ : MeasureTheory.Integrable
      (fun age ↦ (θ ^ 2 / 2) * profileCubic hazardAtZero (hazard age)) μ :=
    hcubicIntegrable.const_mul (θ ^ 2 / 2)
  have hsub :
      (∫ age, resetChannel hazardAtZero (hazard age) θ -
          (θ * (hazard age * (hazardAtZero - hazard age)) +
            (θ ^ 2 / 2) * profileCubic hazardAtZero (hazard age)) ∂μ) =
        (∫ age, resetChannel hazardAtZero (hazard age) θ ∂μ) -
          ∫ age, (θ * (hazard age * (hazardAtZero - hazard age)) +
            (θ ^ 2 / 2) * profileCubic hazardAtZero (hazard age)) ∂μ := by
    exact MeasureTheory.integral_sub (hresetIntegrable θ)
      (hlinearθ.add hcubicθ)
  have hadd :
      (∫ age, (θ * (hazard age * (hazardAtZero - hazard age)) +
          (θ ^ 2 / 2) * profileCubic hazardAtZero (hazard age)) ∂μ) =
        (∫ age, θ * (hazard age * (hazardAtZero - hazard age)) ∂μ) +
          ∫ age, (θ ^ 2 / 2) * profileCubic hazardAtZero (hazard age) ∂μ := by
    exact MeasureTheory.integral_add hlinearθ hcubicθ
  simp only [measureProfileHamiltonian, measureProfileFirstCoefficient,
    measureProfileMoment]
  simp only [mul_assoc]
  rw [hsub, hadd]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

/-- Full measure-valued profile-dispersion identity from the manuscript. Two
bounded finite profile laws with the same mean hazard have Hamiltonian
difference equal to the difference of their complete first coefficients plus
the feedback-weighted difference of their cubic profile moments, with an
`O(θ³)` remainder. -/
theorem measureProfile_dispersion_expansion
    {Age : Type*} [MeasurableSpace Age]
    (first second : MeasureTheory.Measure Age) (hazard : Age → ℝ)
    (hazardAtZero bound rangeBound : ℝ)
    (feedback : ℝ → ℝ) (linearDrift : MeasureTheory.Measure Age → ℝ)
    (hfirstFinite : first Set.univ < ⊤)
    (hsecondFinite : second Set.univ < ⊤)
    (hrangeNonneg : 0 ≤ rangeBound)
    (hbound : ∀ age, |hazard age| ≤ bound)
    (hrange : ∀ age, |hazardAtZero - hazard age| ≤ rangeBound)
    (hfirstReset : ∀ θ, MeasureTheory.Integrable
      (fun age ↦ resetChannel hazardAtZero (hazard age) θ) first)
    (hsecondReset : ∀ θ, MeasureTheory.Integrable
      (fun age ↦ resetChannel hazardAtZero (hazard age) θ) second)
    (hfirstLinear : MeasureTheory.Integrable
      (fun age ↦ hazard age * (hazardAtZero - hazard age)) first)
    (hsecondLinear : MeasureTheory.Integrable
      (fun age ↦ hazard age * (hazardAtZero - hazard age)) second)
    (hfirstCubic : MeasureTheory.Integrable
      (fun age ↦ profileCubic hazardAtZero (hazard age)) first)
    (hsecondCubic : MeasureTheory.Integrable
      (fun age ↦ profileCubic hazardAtZero (hazard age)) second)
    (hmean : measureProfileMean first hazard = measureProfileMean second hazard) :
    (fun θ ↦
      (measureProfileHamiltonian hazardAtZero feedback linearDrift hazard first θ -
        measureProfileHamiltonian hazardAtZero feedback linearDrift hazard second θ) -
      (θ * (measureProfileFirstCoefficient
          hazardAtZero feedback linearDrift hazard first -
        measureProfileFirstCoefficient
          hazardAtZero feedback linearDrift hazard second) +
        θ ^ 2 / 2 * feedback (measureProfileMean first hazard) *
          (measureProfileMoment first hazard hazardAtZero -
            measureProfileMoment second hazard hazardAtZero))) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hfirst := measureProfileHamiltonian_quadratic_remainder_isBigO
    first hazard hazardAtZero bound rangeBound feedback linearDrift
    hfirstFinite hrangeNonneg hbound hrange hfirstReset hfirstLinear hfirstCubic
  have hsecond := measureProfileHamiltonian_quadratic_remainder_isBigO
    second hazard hazardAtZero bound rangeBound feedback linearDrift
    hsecondFinite hrangeNonneg hbound hrange hsecondReset hsecondLinear hsecondCubic
  have h := hfirst.sub hsecond
  convert h using 1
  funext θ
  rw [hmean]
  ring

/-! ## Supporting-line contact formula -/

/-- Slack between an affine supporting line and a profile payoff. -/
def affineProfileSlack (intercept slope : ℝ) (payoff : ℝ → ℝ) (x : ℝ) : ℝ :=
  intercept + slope * x - payoff x

/-- Exact contact-set formula for an arbitrary probability law.  The
supporting-line slack integrates to the profile-envelope gap, and the gap
vanishes exactly when the law is concentrated on the contact set. -/
theorem exact_contactSet_gap_formula
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (payoff : ℝ → ℝ) (intercept slope mean envelope : ℝ)
    (hpayoffMeasurable : Measurable payoff)
    (hpayoffIntegrable : MeasureTheory.Integrable payoff μ)
    (hidIntegrable : MeasureTheory.Integrable (fun x : ℝ ↦ x) μ)
    (hmean : (∫ x, x ∂μ) = mean)
    (hsupportAtMean : intercept + slope * mean = envelope)
    (hmajorizes : ∀ x, payoff x ≤ intercept + slope * x) :
    (envelope - ∫ x, payoff x ∂μ =
        ∫ x, affineProfileSlack intercept slope payoff x ∂μ) ∧
      (envelope - ∫ x, payoff x ∂μ = 0 ↔
        μ {x | affineProfileSlack intercept slope payoff x = 0} = 1) := by
  have haffineIntegrable : MeasureTheory.Integrable
      (fun x : ℝ ↦ intercept + slope * x) μ :=
    (MeasureTheory.integrable_const intercept).add (hidIntegrable.const_mul slope)
  have hslackIntegrable : MeasureTheory.Integrable
      (affineProfileSlack intercept slope payoff) μ := by
    simpa only [affineProfileSlack] using haffineIntegrable.sub hpayoffIntegrable
  have haffineIntegral :
      (∫ x, intercept + slope * x ∂μ) = intercept + slope * mean := by
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const intercept)
      (hidIntegrable.const_mul slope)]
    rw [MeasureTheory.integral_const_mul, hmean]
    simp
  have hformula : envelope - ∫ x, payoff x ∂μ =
      ∫ x, affineProfileSlack intercept slope payoff x ∂μ := by
    rw [show (∫ x, affineProfileSlack intercept slope payoff x ∂μ) =
        (∫ x, intercept + slope * x ∂μ) - ∫ x, payoff x ∂μ by
      simpa only [affineProfileSlack] using
        MeasureTheory.integral_sub haffineIntegrable hpayoffIntegrable]
    rw [haffineIntegral, hsupportAtMean]
  refine ⟨hformula, ?_⟩
  rw [hformula]
  have hslackNonneg : ∀ x, 0 ≤ affineProfileSlack intercept slope payoff x := by
    intro x
    unfold affineProfileSlack
    linarith [hmajorizes x]
  rw [MeasureTheory.integral_eq_zero_iff_of_nonneg hslackNonneg hslackIntegrable]
  apply MeasureTheory.ae_iff_prob_eq_one
  exact (measurable_const.add (measurable_const.mul measurable_id)).sub
    hpayoffMeasurable |>.eq measurable_const

/-- A probability measure supported on two distinct points is uniquely
determined by its mean, with exactly the barycentric weights used by the
adaptive two-age envelope. -/
theorem probabilityMeasure_eq_adaptiveTwoPoint
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (lower upper mean : ℝ) (hlu : lower < upper)
    (hidIntegrable : MeasureTheory.Integrable (fun x : ℝ ↦ x) μ)
    (hmean : (∫ x, x ∂μ) = mean)
    (hsupport : ∀ᵐ x ∂μ, x = lower ∨ x = upper) :
    μ = ENNReal.ofReal ((upper - mean) / (upper - lower)) •
          MeasureTheory.Measure.dirac lower +
        ENNReal.ofReal ((mean - lower) / (upper - lower)) •
          MeasureTheory.Measure.dirac upper := by
  classical
  have hne : lower ≠ upper := ne_of_lt hlu
  have hset : Set.univ =ᵐ[μ] ({lower} ∪ {upper} : Set ℝ) := by
    filter_upwards [hsupport] with x hx
    apply propext
    constructor
    · intro _
      simpa only [Set.mem_union, Set.mem_singleton_iff] using hx
    · intro _
      trivial
  have hrestrict : μ.restrict ({lower} ∪ {upper}) = μ :=
    MeasureTheory.Measure.restrict_eq_self_of_ae_mem <| by
      filter_upwards [hsupport] with x hx
      simpa only [Set.mem_union, Set.mem_singleton_iff] using hx
  have hrepresentation :
      μ = μ {lower} • MeasureTheory.Measure.dirac lower +
        μ {upper} • MeasureTheory.Measure.dirac upper := by
    calc
      μ = μ.restrict ({lower} ∪ {upper}) := hrestrict.symm
      _ = μ.restrict {lower} + μ.restrict {upper} := by
        rw [MeasureTheory.Measure.restrict_union
          (Set.disjoint_singleton.2 hne) (measurableSet_singleton upper)]
      _ = μ {lower} • MeasureTheory.Measure.dirac lower +
          μ {upper} • MeasureTheory.Measure.dirac upper := by
        rw [MeasureTheory.Measure.restrict_singleton,
          MeasureTheory.Measure.restrict_singleton]
  have hglobalIntegral :
      (∫ x, x ∂μ) = ∫ x in ({lower} ∪ {upper} : Set ℝ), x ∂μ := by
    rw [← MeasureTheory.setIntegral_univ]
    exact MeasureTheory.setIntegral_congr_set hset
  have hlowerOn : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) {lower} μ :=
    hidIntegrable.integrableOn
  have hupperOn : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) {upper} μ :=
    hidIntegrable.integrableOn
  have hmeanMass :
      μ.real {lower} * lower + μ.real {upper} * upper = mean := by
    rw [hglobalIntegral, MeasureTheory.setIntegral_union
      (Set.disjoint_singleton.2 hne) (measurableSet_singleton upper)
        hlowerOn hupperOn,
      MeasureTheory.integral_singleton, MeasureTheory.integral_singleton] at hmean
    simpa [smul_eq_mul, mul_comm] using hmean
  have hsupportMeasure : μ ({lower} ∪ {upper}) = 1 := by
    apply (MeasureTheory.mem_ae_iff_prob_eq_one
      (measurableSet_singleton lower |>.union (measurableSet_singleton upper))).mp
    filter_upwards [hsupport] with x hx
    simpa only [Set.mem_union, Set.mem_singleton_iff] using hx
  have hmassENN : μ {lower} + μ {upper} = 1 := by
    rw [← MeasureTheory.measure_union (Set.disjoint_singleton.2 hne)
      (measurableSet_singleton upper)]
    exact hsupportMeasure
  have hlowerFinite : μ {lower} ≠ ⊤ :=
    (MeasureTheory.measure_ne_top μ {lower})
  have hupperFinite : μ {upper} ≠ ⊤ :=
    (MeasureTheory.measure_ne_top μ {upper})
  have hmassReal : μ.real {lower} + μ.real {upper} = 1 := by
    have := congrArg ENNReal.toReal hmassENN
    simpa [MeasureTheory.measureReal_def, ENNReal.toReal_add hlowerFinite hupperFinite] using this
  have hlowerMass :
      μ.real {lower} = (upper - mean) / (upper - lower) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne.symm)).2
    calc
      μ.real {lower} * (upper - lower) =
          upper * (μ.real {lower} + μ.real {upper}) -
            (μ.real {lower} * lower + μ.real {upper} * upper) := by ring
      _ = upper * 1 - mean := by rw [hmassReal, hmeanMass]
      _ = upper - mean := by ring
  have hupperMass :
      μ.real {upper} = (mean - lower) / (upper - lower) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne.symm)).2
    calc
      μ.real {upper} * (upper - lower) =
          (μ.real {lower} * lower + μ.real {upper} * upper) -
            lower * (μ.real {lower} + μ.real {upper}) := by ring
      _ = mean - lower * 1 := by rw [hmeanMass, hmassReal]
      _ = mean - lower := by ring
  rw [hrepresentation]
  congr 2
  · rw [← ENNReal.ofReal_toReal hlowerFinite]
    exact congrArg ENNReal.ofReal hlowerMass
  · rw [← ENNReal.ofReal_toReal hupperFinite]
    exact congrArg ENNReal.ofReal hupperMass

/-- Full two-contact rigidity form of the exact contact-set proposition.
Besides the exact integral formula and its zero-set characterization, a
supporting line with precisely two distinct contacts forces the unique
barycentric two-point probability law. -/
theorem exact_contactSet_gap_twoPoint_rigidity
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (payoff : ℝ → ℝ) (intercept slope mean envelope lower upper : ℝ)
    (hpayoffMeasurable : Measurable payoff)
    (hpayoffIntegrable : MeasureTheory.Integrable payoff μ)
    (hidIntegrable : MeasureTheory.Integrable (fun x : ℝ ↦ x) μ)
    (hmean : (∫ x, x ∂μ) = mean)
    (hsupportAtMean : intercept + slope * mean = envelope)
    (hmajorizes : ∀ x, payoff x ≤ intercept + slope * x)
    (hlu : lower < upper)
    (hcontacts :
      {x | affineProfileSlack intercept slope payoff x = 0} =
        ({lower} ∪ {upper} : Set ℝ)) :
    (envelope - ∫ x, payoff x ∂μ =
        ∫ x, affineProfileSlack intercept slope payoff x ∂μ) ∧
      (envelope - ∫ x, payoff x ∂μ = 0 ↔
        μ {x | affineProfileSlack intercept slope payoff x = 0} = 1) ∧
      (envelope - ∫ x, payoff x ∂μ = 0 →
        μ = ENNReal.ofReal ((upper - mean) / (upper - lower)) •
              MeasureTheory.Measure.dirac lower +
            ENNReal.ofReal ((mean - lower) / (upper - lower)) •
              MeasureTheory.Measure.dirac upper) := by
  have hbase := exact_contactSet_gap_formula μ payoff intercept slope mean envelope
    hpayoffMeasurable hpayoffIntegrable hidIntegrable hmean hsupportAtMean hmajorizes
  refine ⟨hbase.1, hbase.2, ?_⟩
  intro hgap
  apply probabilityMeasure_eq_adaptiveTwoPoint μ lower upper mean hlu hidIntegrable hmean
  have hcontactMass :
      μ {x | affineProfileSlack intercept slope payoff x = 0} = 1 :=
    hbase.2.mp hgap
  have hcontactMeasurable :
      MeasurableSet {x | affineProfileSlack intercept slope payoff x = 0} :=
    by
      change MeasurableSet {x | intercept + slope * x - payoff x = 0}
      exact measurableSet_eq_fun
        ((measurable_const.add (measurable_const.mul measurable_id)).sub
          hpayoffMeasurable) measurable_const
  have haeContact :
      ∀ᵐ x ∂μ, x ∈ {x | affineProfileSlack intercept slope payoff x = 0} :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hcontactMeasurable).mpr hcontactMass
  filter_upwards [haeContact] with x hx
  have hx' : x ∈ {x | affineProfileSlack intercept slope payoff x = 0} := hx
  rw [hcontacts] at hx'
  simpa only [Set.mem_union, Set.mem_singleton_iff] using hx'

/-- Strict-contact modulus on a profile domain: the infimum of slack divided
by squared distance away from the contact set. -/
noncomputable def strictContactModulus
    (slack : ℝ → ℝ) (contact domain : Set ℝ) : ℝ :=
  sInf {value | ∃ x ∈ domain \ contact,
    value = slack x / Metric.infDist x contact ^ 2}

/-- The exact contact formula quantitatively controls squared distance from
the contact set.  This is the integral part of the manuscript's quadratic
profile-penalty corollary, stated with the actual infimum modulus. -/
theorem quadratic_profile_penalty
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (payoff : ℝ → ℝ) (intercept slope mean envelope : ℝ)
    (contact domain : Set ℝ)
    (hpayoffMeasurable : Measurable payoff)
    (hpayoffIntegrable : MeasureTheory.Integrable payoff μ)
    (hidIntegrable : MeasureTheory.Integrable (fun x : ℝ ↦ x) μ)
    (hmean : (∫ x, x ∂μ) = mean)
    (hsupportAtMean : intercept + slope * mean = envelope)
    (hmajorizes : ∀ x, payoff x ≤ intercept + slope * x)
    (hcontactClosed : IsClosed contact) (hcontactNonempty : contact.Nonempty)
    (hsupported : ∀ᵐ x ∂μ, x ∈ domain)
    (hmodulusBdd : BddBelow
      {value | ∃ x ∈ domain \ contact,
        value = affineProfileSlack intercept slope payoff x /
          Metric.infDist x contact ^ 2})
    (hdistanceIntegrable : MeasureTheory.Integrable
      (fun x ↦ Metric.infDist x contact ^ 2) μ) :
    strictContactModulus
        (affineProfileSlack intercept slope payoff) contact domain *
          ∫ x, Metric.infDist x contact ^ 2 ∂μ ≤
      envelope - ∫ x, payoff x ∂μ := by
  have hbase := exact_contactSet_gap_formula μ payoff intercept slope mean envelope
    hpayoffMeasurable hpayoffIntegrable hidIntegrable hmean hsupportAtMean hmajorizes
  have haffineIntegrable : MeasureTheory.Integrable
      (fun x : ℝ ↦ intercept + slope * x) μ :=
    (MeasureTheory.integrable_const intercept).add (hidIntegrable.const_mul slope)
  have hslackIntegrable : MeasureTheory.Integrable
      (affineProfileSlack intercept slope payoff) μ := by
    simpa only [affineProfileSlack] using haffineIntegrable.sub hpayoffIntegrable
  rw [hbase.1]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae
    (hdistanceIntegrable.const_mul
      (strictContactModulus
        (affineProfileSlack intercept slope payoff) contact domain))
    hslackIntegrable
  filter_upwards [hsupported] with x hxdomain
  by_cases hxcontact : x ∈ contact
  · rw [Metric.infDist_zero_of_mem hxcontact]
    unfold affineProfileSlack
    linarith [hmajorizes x]
  · have hdistPos : 0 < Metric.infDist x contact :=
      (hcontactClosed.notMem_iff_infDist_pos hcontactNonempty).mp hxcontact
    have hratio :
        strictContactModulus
            (affineProfileSlack intercept slope payoff) contact domain ≤
          affineProfileSlack intercept slope payoff x /
            Metric.infDist x contact ^ 2 := by
      apply csInf_le hmodulusBdd
      exact ⟨x, ⟨hxdomain, hxcontact⟩, rfl⟩
    exact (le_div_iff₀ (sq_pos_of_pos hdistPos)).mp hratio

/-- Mean hazard of an equal-weight law on two hazard values. -/
noncomputable def twoPointMean (law : ℝ × ℝ) : ℝ :=
  (law.1 + law.2) / 2

/-- Cubic profile moment of an equal-weight law on two hazard values. -/
noncomputable def twoPointProfileMoment (hazardAtZero : ℝ) (law : ℝ × ℝ) : ℝ :=
  (profileCubic hazardAtZero law.1 + profileCubic hazardAtZero law.2) / 2

/-- The exact two-point specialization of the manuscript's hazard-moment
Hamiltonian.  `linearDrift` contains the transport and first-order profile
term; `feedback` is the scalar multiplier `c(M)`. -/
noncomputable def twoPointHazardHamiltonian
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ℝ × ℝ) → ℝ) (law : ℝ × ℝ) (θ : ℝ) : ℝ :=
  θ * linearDrift law + feedback (twoPointMean law) *
    ((resetChannel hazardAtZero law.1 θ +
      resetChannel hazardAtZero law.2 θ) / 2)

/-- Linear coefficient in the small-momentum expansion of the two-point
hazard Hamiltonian. -/
noncomputable def twoPointFirstProfileCoefficient
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ℝ × ℝ) → ℝ) (law : ℝ × ℝ) : ℝ :=
  linearDrift law + feedback (twoPointMean law) *
    ((law.1 * (hazardAtZero - law.1) +
      law.2 * (hazardAtZero - law.2)) / 2)

/-- Third-order small-momentum expansion of one two-point profile
Hamiltonian. -/
theorem twoPointHazardHamiltonian_quadratic_remainder_isBigO
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ℝ × ℝ) → ℝ) (law : ℝ × ℝ) :
    (fun θ ↦
      twoPointHazardHamiltonian hazardAtZero feedback linearDrift law θ -
        (θ * twoPointFirstProfileCoefficient
            hazardAtZero feedback linearDrift law +
          θ ^ 2 / 2 * feedback (twoPointMean law) *
            twoPointProfileMoment hazardAtZero law)) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hx := resetChannel_quadratic_remainder_isBigO hazardAtZero law.1
  have hy := resetChannel_quadratic_remainder_isBigO hazardAtZero law.2
  have h := (hx.add hy).const_mul_left (feedback (twoPointMean law) / 2)
  convert h using 1
  funext θ
  simp only [twoPointHazardHamiltonian, twoPointFirstProfileCoefficient,
    twoPointProfileMoment]
  ring

/-- Exact finite-law form of the manuscript's profile-dispersion expansion:
for equal-mean laws, the hidden-profile Hamiltonian difference has the stated
linear term, cubic profile-moment quadratic term, and an `O(θ³)` remainder. -/
theorem twoPoint_profile_dispersion_expansion
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ℝ × ℝ) → ℝ) (first second : ℝ × ℝ)
    (hmean : twoPointMean first = twoPointMean second) :
    (fun θ ↦
      (twoPointHazardHamiltonian hazardAtZero feedback linearDrift first θ -
        twoPointHazardHamiltonian hazardAtZero feedback linearDrift second θ) -
      (θ * (twoPointFirstProfileCoefficient
          hazardAtZero feedback linearDrift first -
        twoPointFirstProfileCoefficient
          hazardAtZero feedback linearDrift second) +
        θ ^ 2 / 2 * feedback (twoPointMean first) *
          (twoPointProfileMoment hazardAtZero first -
            twoPointProfileMoment hazardAtZero second))) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hfirst := twoPointHazardHamiltonian_quadratic_remainder_isBigO
    hazardAtZero feedback linearDrift first
  have hsecond := twoPointHazardHamiltonian_quadratic_remainder_isBigO
    hazardAtZero feedback linearDrift second
  have h := hfirst.sub hsecond
  convert h using 1
  funext θ
  rw [hmean]
  ring

/-! ## Arbitrary finite profile laws -/

section FiniteProfile

variable {ι : Type*} [Fintype ι]

/-- Mean hazard of a finite weighted profile. -/
noncomputable def finiteProfileMean (weight hazard : ι → ℝ) : ℝ :=
  ∑ i, weight i * hazard i

/-- Cubic dispersion moment of a finite weighted profile. -/
noncomputable def finiteProfileMoment
    (hazardAtZero : ℝ) (weight hazard : ι → ℝ) : ℝ :=
  ∑ i, weight i * profileCubic hazardAtZero (hazard i)

/-- Exact finite-profile specialization of the hazard-moment Hamiltonian. -/
noncomputable def finiteProfileHamiltonian
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ι → ℝ) → (ι → ℝ) → ℝ)
    (weight hazard : ι → ℝ) (θ : ℝ) : ℝ :=
  θ * linearDrift weight hazard + feedback (finiteProfileMean weight hazard) *
    ∑ i, weight i * resetChannel hazardAtZero (hazard i) θ

/-- First-order coefficient of a finite profile Hamiltonian. -/
noncomputable def finiteProfileFirstCoefficient
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ι → ℝ) → (ι → ℝ) → ℝ)
    (weight hazard : ι → ℝ) : ℝ :=
  linearDrift weight hazard + feedback (finiteProfileMean weight hazard) *
    ∑ i, weight i * hazard i * (hazardAtZero - hazard i)

/-- Every finite weighted profile has the exact quadratic momentum expansion
with a third-order remainder. No positivity or normalization is needed for
this algebraic statement. -/
theorem finiteProfileHamiltonian_quadratic_remainder_isBigO
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ι → ℝ) → (ι → ℝ) → ℝ)
    (weight hazard : ι → ℝ) :
    (fun θ ↦
      finiteProfileHamiltonian hazardAtZero feedback linearDrift weight hazard θ -
        (θ * finiteProfileFirstCoefficient
            hazardAtZero feedback linearDrift weight hazard +
          θ ^ 2 / 2 * feedback (finiteProfileMean weight hazard) *
            finiteProfileMoment hazardAtZero weight hazard)) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hsum :
      (fun θ ↦ ∑ i, feedback (finiteProfileMean weight hazard) * weight i *
        (resetChannel hazardAtZero (hazard i) θ -
          (θ * hazard i * (hazardAtZero - hazard i) +
            θ ^ 2 / 2 * profileCubic hazardAtZero (hazard i)))) =O[nhds 0]
        (fun θ : ℝ ↦ θ ^ 3) := by
    exact Asymptotics.IsBigO.sum fun i _ ↦
      (resetChannel_quadratic_remainder_isBigO
        hazardAtZero (hazard i)).const_mul_left
          (feedback (finiteProfileMean weight hazard) * weight i)
  convert hsum using 1
  funext θ
  simp only [finiteProfileHamiltonian, finiteProfileFirstCoefficient,
    finiteProfileMoment]
  simp_rw [mul_sub, mul_add]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Finite-profile form of the manuscript's dispersion observable: equal
mean profiles differ by the difference of their full first coefficients and
their cubic profile moments, up to `O(θ³)`. -/
theorem finiteProfile_dispersion_expansion
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ι → ℝ) → (ι → ℝ) → ℝ)
    (firstWeight firstHazard secondWeight secondHazard : ι → ℝ)
    (hmean : finiteProfileMean firstWeight firstHazard =
      finiteProfileMean secondWeight secondHazard) :
    (fun θ ↦
      (finiteProfileHamiltonian hazardAtZero feedback linearDrift
          firstWeight firstHazard θ -
        finiteProfileHamiltonian hazardAtZero feedback linearDrift
          secondWeight secondHazard θ) -
      (θ * (finiteProfileFirstCoefficient hazardAtZero feedback linearDrift
          firstWeight firstHazard -
        finiteProfileFirstCoefficient hazardAtZero feedback linearDrift
          secondWeight secondHazard) +
        θ ^ 2 / 2 * feedback (finiteProfileMean firstWeight firstHazard) *
          (finiteProfileMoment hazardAtZero firstWeight firstHazard -
            finiteProfileMoment hazardAtZero secondWeight secondHazard))) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 3) := by
  have hfirst := finiteProfileHamiltonian_quadratic_remainder_isBigO
    hazardAtZero feedback linearDrift firstWeight firstHazard
  have hsecond := finiteProfileHamiltonian_quadratic_remainder_isBigO
    hazardAtZero feedback linearDrift secondWeight secondHazard
  have h := hfirst.sub hsecond
  convert h using 1
  funext θ
  rw [hmean]
  ring

end FiniteProfile

/-- The transport contribution is linear in momentum, so the exact second
momentum derivative of the two-point hazard Hamiltonian is the feedback
multiplier times the averaged cubic profile observable. -/
theorem twoPointHazardHamiltonian_secondDerivative
    (hazardAtZero : ℝ) (feedback : ℝ → ℝ)
    (linearDrift : (ℝ × ℝ) → ℝ) (law : ℝ × ℝ) :
    HasDerivAt
      (deriv (twoPointHazardHamiltonian hazardAtZero feedback linearDrift law))
      (feedback (twoPointMean law) * twoPointProfileMoment hazardAtZero law) 0 := by
  have hfirst : ∀ θ : ℝ,
      HasDerivAt
        (twoPointHazardHamiltonian hazardAtZero feedback linearDrift law)
        (linearDrift law + feedback (twoPointMean law) *
          ((deriv (resetChannel hazardAtZero law.1) θ +
            deriv (resetChannel hazardAtZero law.2) θ) / 2)) θ := by
    intro θ
    have hx := (resetChannel_hasDerivAt hazardAtZero law.1 θ).congr_deriv
      (resetChannel_hasDerivAt hazardAtZero law.1 θ).deriv.symm
    have hy := (resetChannel_hasDerivAt hazardAtZero law.2 θ).congr_deriv
      (resetChannel_hasDerivAt hazardAtZero law.2 θ).deriv.symm
    unfold twoPointHazardHamiltonian
    convert ((hasDerivAt_id θ).mul_const (linearDrift law)).add
      ((hx.add hy).div_const 2 |>.const_mul (feedback (twoPointMean law))) using 1
    all_goals ring
  have hderiv :
      deriv (twoPointHazardHamiltonian hazardAtZero feedback linearDrift law) =
        fun θ ↦ linearDrift law + feedback (twoPointMean law) *
          ((deriv (resetChannel hazardAtZero law.1) θ +
            deriv (resetChannel hazardAtZero law.2) θ) / 2) := by
    funext θ
    exact (hfirst θ).deriv
  rw [hderiv]
  have hprofiles :=
    ((resetChannel_secondDerivative hazardAtZero law.1).add
      (resetChannel_secondDerivative hazardAtZero law.2)).div_const 2
  convert (hasDerivAt_const (x := (0 : ℝ)) (linearDrift law)).add
    (hprofiles.const_mul (feedback (twoPointMean law))) using 1
  all_goals simp [twoPointProfileMoment]

/-- Exact Jensen gap of the cubic profile observable under an equal-weight
two-point law symmetric about its mean. -/
theorem symmetric_profileCubic_gap (hazardAtZero mean radius : ℝ) :
    (profileCubic hazardAtZero (mean - radius) +
        profileCubic hazardAtZero (mean + radius)) / 2 -
      profileCubic hazardAtZero mean =
        radius ^ 2 * (3 * mean - 2 * hazardAtZero) := by
  unfold profileCubic
  ring

/-- Mean-only representation restricted to Dirac laws and equal two-point
mixtures whose support lies in a set `I`.  These two elementary law classes
already suffice to disprove one-moment closure. -/
def HasDiracAndMidpointProfileClosureOn
    (I : Set ℝ) (hazardAtZero : ℝ) : Prop :=
  ∃ closure : ℝ → ℝ,
    (∀ x ∈ I, closure x = profileCubic hazardAtZero x) ∧
    (∀ x ∈ I, ∀ y ∈ I,
      closure ((x + y) / 2) =
        (profileCubic hazardAtZero x + profileCubic hazardAtZero y) / 2)

/-- Every nondegenerate interval contains a symmetric two-point law whose
cubic Jensen gap is nonzero. -/
theorem exists_symmetric_profileCubic_witness
    (hazardAtZero lower upper : ℝ) (hlu : lower < upper) :
    ∃ mean radius,
      lower < mean - radius ∧ mean + radius < upper ∧
      0 < radius ∧ 3 * mean ≠ 2 * hazardAtZero := by
  let radius := (upper - lower) / 8
  let firstMean := (3 * lower + upper) / 4
  let secondMean := (lower + 3 * upper) / 4
  have hradius : 0 < radius := by
    dsimp [radius]
    linarith
  by_cases hfirst : 3 * firstMean ≠ 2 * hazardAtZero
  · refine ⟨firstMean, radius, ?_, ?_, hradius, hfirst⟩
    · dsimp [firstMean, radius]
      linarith
    · dsimp [firstMean, radius]
      linarith
  · have hsecond : 3 * secondMean ≠ 2 * hazardAtZero := by
      intro heq
      apply hfirst
      dsimp [firstMean, secondMean] at heq ⊢
      linarith
    refine ⟨secondMean, radius, ?_, ?_, hradius, hsecond⟩
    · dsimp [secondMean, radius]
      linarith
    · dsimp [secondMean, radius]
      linarith

/-- The cubic profile moment cannot be represented by the mean alone on any
nondegenerate interval, already for Dirac and equal two-point probability
laws. -/
theorem no_profileCubic_mean_only_closure_on_Icc
    (hazardAtZero lower upper : ℝ) (hlu : lower < upper) :
    ¬ HasDiracAndMidpointProfileClosureOn
      (Set.Icc lower upper) hazardAtZero := by
  intro hclosure
  obtain ⟨closure, hdirac, hmidpoint⟩ := hclosure
  obtain ⟨mean, radius, hlower, hupper, hradius, hcritical⟩ :=
    exists_symmetric_profileCubic_witness hazardAtZero lower upper hlu
  let x := mean - radius
  let y := mean + radius
  have hx : x ∈ Set.Icc lower upper := by
    constructor
    · exact hlower.le
    · dsimp [x]
      linarith
  have hy : y ∈ Set.Icc lower upper := by
    constructor
    · dsimp [y]
      linarith
    · exact hupper.le
  have hmean : mean ∈ Set.Icc lower upper := by
    constructor <;> linarith
  have hxy : (x + y) / 2 = mean := by
    dsimp [x, y]
    ring
  have heq := hmidpoint x hx y hy
  rw [hxy, hdirac mean hmean] at heq
  have hgap := symmetric_profileCubic_gap hazardAtZero mean radius
  have hnonzero : radius ^ 2 * (3 * mean - 2 * hazardAtZero) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 hradius.ne') (sub_ne_zero.mpr hcritical)
  apply hnonzero
  rw [← hgap]
  dsimp [x, y] at heq
  linarith

/-- Exact no-closure theorem for the two-point probability laws already
contained in any nondegenerate interval of hazard values.  The feedback
multiplier is required to be nonzero on that interval, as is the
manuscript's positive multiplier `c(M)`.  An arbitrary linear transport
term is allowed because it has zero second momentum derivative. -/
theorem no_oneMoment_twoPointHazardHamiltonian_closure
    (hazardAtZero lower upper : ℝ) (hlu : lower < upper)
    (feedback : ℝ → ℝ) (linearDrift : (ℝ × ℝ) → ℝ)
    (hfeedback : ∀ mean ∈ Set.Icc lower upper, feedback mean ≠ 0) :
    ¬ ∃ reducedHamiltonian : ℝ → ℝ → ℝ, ∃ ε > 0,
      ∀ law : {law : ℝ × ℝ //
          law.1 ∈ Set.Icc lower upper ∧ law.2 ∈ Set.Icc lower upper},
        ∀ θ, |θ| < ε →
          twoPointHazardHamiltonian hazardAtZero feedback linearDrift law θ =
            reducedHamiltonian (twoPointMean law) θ := by
  obtain ⟨mean, radius, hlower, hupper, hradius, hcritical⟩ :=
    exists_symmetric_profileCubic_witness hazardAtZero lower upper hlu
  have hmeanMem : mean ∈ Set.Icc lower upper := by
    constructor <;> linarith
  let diracLaw : {law : ℝ × ℝ //
      law.1 ∈ Set.Icc lower upper ∧ law.2 ∈ Set.Icc lower upper} :=
    ⟨(mean, mean), hmeanMem, hmeanMem⟩
  let spreadLaw : {law : ℝ × ℝ //
      law.1 ∈ Set.Icc lower upper ∧ law.2 ∈ Set.Icc lower upper} :=
    ⟨(mean - radius, mean + radius),
      ⟨hlower.le, by linarith⟩, ⟨by linarith, hupper.le⟩⟩
  have hsameMean : twoPointMean diracLaw = twoPointMean spreadLaw := by
    simp [twoPointMean, diracLaw, spreadLaw]
  have hmomentNe :
      profileCubic hazardAtZero mean ≠
        (profileCubic hazardAtZero (mean - radius) +
          profileCubic hazardAtZero (mean + radius)) / 2 := by
    intro heq
    have hgap := symmetric_profileCubic_gap hazardAtZero mean radius
    have hnonzero : radius ^ 2 * (3 * mean - 2 * hazardAtZero) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hradius.ne') (sub_ne_zero.mpr hcritical)
    apply hnonzero
    linarith
  have hsecondNe :
      feedback (twoPointMean diracLaw) *
          twoPointProfileMoment hazardAtZero diracLaw ≠
        feedback (twoPointMean spreadLaw) *
          twoPointProfileMoment hazardAtZero spreadLaw := by
    intro heq
    have heq' :
        feedback mean * profileCubic hazardAtZero mean =
          feedback mean *
            ((profileCubic hazardAtZero (mean - radius) +
              profileCubic hazardAtZero (mean + radius)) / 2) := by
      simpa [twoPointMean, twoPointProfileMoment, diracLaw, spreadLaw] using heq
    exact hmomentNe (mul_left_cancel₀ (hfeedback mean hmeanMem) heq')
  exact secondDerivative_obstructs_mean_only_closure
    (fun law ↦ twoPointMean law.1)
    (fun law ↦ feedback (twoPointMean law.1) *
      twoPointProfileMoment hazardAtZero law.1)
    (fun law ↦ twoPointHazardHamiltonian hazardAtZero feedback linearDrift law.1)
    (first := diracLaw) (secondLaw := spreadLaw) hsameMean hsecondNe
    (fun law ↦ twoPointHazardHamiltonian_secondDerivative
      hazardAtZero feedback linearDrift law.1)

end ProfileObstruction
end Renewal
