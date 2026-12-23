import Curvature.Reach.Bounds
import Curvature.MathlibExt.BernoulliOrder
import Curvature.MathlibExt.LogIntervals

/-!
# Reach under uncertain contact probabilities (C.6)

The pathwise coupling works for arbitrary common thresholds. To identify the
actual product probabilities we use a finite monotonicity argument directly.
No monotonicity of the numerical upper estimate is required.
-/

namespace Curvature
namespace TemporalGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

theorem open_walk_mono {S : Finset (Fin m)} {ω ω' : Fin m → Bool}
    (h : ∀ e, ω e = true → ω' e = true) {i j : V} {k : ℕ} {t : ℝ}
    (w : G.OpenWalkIn S ω i j k t) : G.OpenWalkIn S ω' i j k t := by
  induction w with
  | single he ho hend => exact .single he (h _ ho) hend
  | step _ he ho hend ht ih => exact .step ih he (h _ ho) hend ht

theorem fullReachEvent_mono (i j : V) (D : ℝ) {x y : Fin m → Bool}
    (h : ∀ e, x e = true → y e = true) :
    G.fullReachEvent i j D x → G.fullReachEvent i j D y := by
  rintro (rfl | ⟨k,t,w⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨k, t, G.open_walk_mono h w⟩

/-- With a common threshold on each event, every reachable target at p
remains reachable at q. No distribution on the thresholds is needed here. -/
theorem coupled_full_reach_mono (i j : V) (D : ℝ) {p q : Fin m → ℝ}
    (hpq : p ≤ q) (v : Fin m → ℝ) :
    G.fullReachEvent i j D (fun e => decide (v e ≤ p e)) →
    G.fullReachEvent i j D (fun e => decide (v e ≤ q e)) := by
  apply G.fullReachEvent_mono
  intro e he
  exact decide_eq_true ((of_decide_eq_true he).trans (hpq e))

open MeasureTheory

/-- Eventwise thresholds can have any common finite measure. Independent
uniform thresholds specialize this inequality to the paper's coupling. -/
theorem coupled_mean_mono (i : V) (D : ℝ) (μ : Measure (Fin m → ℝ))
    [IsFiniteMeasure μ] :
    Monotone (fun p : Fin m → ℝ => ∑ j : V,
      μ.real {v | G.fullReachEvent i j D (fun e => decide (v e ≤ p e))}) := by
  intro p q hpq
  exact Finset.sum_le_sum fun j _ =>
    measureReal_mono (fun v hv => G.coupled_full_reach_mono i j D hpq v hv)

end TemporalGraph

theorem weighted_reach_certificate {A : Type*} [Fintype A] (w L R H : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (bound : ∀ i, L i ≤ R i ∧ R i ≤ H i) :
    (∑ i, w i * L i) ≤ ∑ i, w i * R i ∧ (∑ i, w i * R i) ≤ ∑ i, w i * H i :=
  ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i).1 (hw i),
   Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i).2 (hw i)⟩

theorem strict_policy_order {x y upper lower : ℝ} (hx : x ≤ upper)
    (hy : lower ≤ y) (gap : upper < lower) : x < y :=
  lt_of_le_of_lt hx (lt_of_lt_of_le gap hy)

namespace TemporalGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

/-- Monotonicity for the same independent law used to compute the two-hop
and full-reach probabilities in the pointwise theorem. -/
theorem meanReach_mono (i : V) (D : ℝ) {p q : Fin m → ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    G.meanReach i D p ≤ G.meanReach i D q :=
  add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    bernProb_mono_rates hp hpq hq (A := G.fullReachEvent i j D)
      fun _ _ h => G.fullReachEvent_mono i j D h)

/-- C.6 on the original schedule. Both endpoints are derived from C.4,
using only the componentwise probability box. -/
theorem endpoint_reach_certificate (i : V) (D : ℝ) {lo p hi : Fin m → ℝ}
    (h0 : 0 ≤ lo) (hl : lo ≤ p) (hu : p ≤ hi) (h1 : hi ≤ 1) :
    G.twoHopMean i D lo ≤ G.meanReach i D p ∧
    G.meanReach i D p ≤ G.upperReach i D hi := by
  have low := G.certified_multihop_sandwich_exact i D h0 (hl.trans (hu.trans h1))
  have high := G.certified_multihop_sandwich_exact i D (h0.trans (hl.trans hu)) h1
  exact ⟨low.1.trans (G.meanReach_mono i D h0 hl (hu.trans h1)),
    (G.meanReach_mono i D (h0.trans hl) hu h1).trans high.2.1⟩

end TemporalGraph

/-- A schedule and one admissible set of rates. All comparison theorems
quantify over these data, so the policy guarantee is uniform in the box. -/
structure ReachScenario (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) where
  graph : TemporalGraph V m
  source : V
  deadline : ℝ
  lo : Fin m → ℝ
  p : Fin m → ℝ
  hi : Fin m → ℝ
  nonneg : 0 ≤ lo
  lower : lo ≤ p
  upper : p ≤ hi
  le_one : hi ≤ 1

namespace ReachScenario
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {m n : ℕ} (X : ReachScenario V m) (Y : ReachScenario W n)

noncomputable def floorReach := X.graph.twoHopMean X.source X.deadline X.lo
noncomputable def actual := X.graph.meanReach X.source X.deadline X.p
noncomputable def ceilingReach := X.graph.upperReach X.source X.deadline X.hi

theorem bounds : X.floorReach ≤ X.actual ∧ X.actual ≤ X.ceilingReach :=
  X.graph.endpoint_reach_certificate X.source X.deadline X.nonneg X.lower X.upper X.le_one

theorem positive : 0 < X.floorReach :=
  X.graph.twoHopMean_pos X.source X.deadline X.nonneg (X.lower.trans (X.upper.trans X.le_one))

/-- Schedules need no common vertex set, deadline, contact count or rates. -/
theorem policy_order (gap : X.ceilingReach < Y.floorReach) : X.actual < Y.actual :=
  strict_policy_order X.bounds.2 Y.bounds.1 gap

theorem log_interval :
    Real.log (Y.floorReach / X.ceilingReach) ≤ Real.log (Y.actual / X.actual) ∧
    Real.log (Y.actual / X.actual) ≤ Real.log (Y.ceilingReach / X.floorReach) :=
  log_contrast_bounds X.positive Y.positive X.bounds.1 X.bounds.2 Y.bounds.1 Y.bounds.2

/-- Ensemble members can have different contact counts. -/
theorem weighted_bounds {ι : Type*} [Fintype ι] {count : ι → ℕ}
    (S : ∀ a, ReachScenario V (count a)) (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * (S a).floorReach) ≤ ∑ a, w a * (S a).actual ∧
    (∑ a, w a * (S a).actual) ≤ ∑ a, w a * (S a).ceilingReach :=
  weighted_reach_certificate w (fun a => (S a).floorReach) (fun a => (S a).actual)
    (fun a => (S a).ceilingReach) hw fun a => (S a).bounds

end ReachScenario
end Curvature
