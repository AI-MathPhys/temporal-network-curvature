import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Renewal.AttractiveCoupling

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-!
# Countable attractive graphical schedules

The infinite-volume graphical construction is assembled from consistent
finite prefixes.  This module constructs the deterministic countable-prefix
evolution and proves order preservation and coordinatewise locality at every
index.  It also constructs the projectively consistent independent product
law of all edge clocks.  Chronological merging and thermodynamic limits remain
separate.
-/

namespace Renewal.FinitePDMP

variable {V : Type*} [DecidableEq V]

/-- Two coupled configurations agree on a set of vertices. -/
def AgePairsAgreeOn (vertices : Set V)
    (pair₁ pair₂ : (V → ℝ) × (V → ℝ)) : Prop :=
  ∀ u ∈ vertices, pair₁.1 u = pair₂.1 u ∧ pair₁.2 u = pair₂.2 u

omit [DecidableEq V] in
theorem AgePairsAgreeOn.mono {vertices₁ vertices₂ : Set V}
    {pair₁ pair₂ : (V → ℝ) × (V → ℝ)}
    (hagree : AgePairsAgreeOn vertices₂ pair₁ pair₂)
    (hsub : vertices₁ ⊆ vertices₂) :
    AgePairsAgreeOn vertices₁ pair₁ pair₂ := by
  intro u hu
  exact hagree u (hsub hu)

/-- Applying the same graphical operation to two configurations preserves
their agreement on every prescribed vertex set. -/
theorem applyAttractiveOperation_preserves_agreement
    (vertices : Set V) (op : AttractiveOperation V)
    (pair₁ pair₂ : (V → ℝ) × (V → ℝ))
    (hagree : AgePairsAgreeOn vertices pair₁ pair₂) :
    AgePairsAgreeOn vertices (applyAttractiveOperation op pair₁)
      (applyAttractiveOperation op pair₂) := by
  intro u hu
  have huAgree := hagree u hu
  cases op with
  | flow gap =>
      simp only [applyAttractiveOperation, ageFlow]
      constructor <;> linarith [huAgree.1, huAgree.2]
  | commonReset edge =>
      by_cases hue : u ∈ edge
      · simp [applyAttractiveOperation, resetEdge, hue]
      · simpa [applyAttractiveOperation, resetEdge, hue] using huAgree
  | lowerReset edge =>
      by_cases hue : u ∈ edge
      · simp [applyAttractiveOperation, resetEdge, hue, huAgree.2]
      · simpa [applyAttractiveOperation, resetEdge, hue] using huAgree

theorem applyAttractiveSchedule_preserves_agreement
    (vertices : Set V) (operations : List (AttractiveOperation V))
    (pair₁ pair₂ : (V → ℝ) × (V → ℝ))
    (hagree : AgePairsAgreeOn vertices pair₁ pair₂) :
    AgePairsAgreeOn vertices (applyAttractiveSchedule operations pair₁)
      (applyAttractiveSchedule operations pair₂) := by
  induction operations generalizing pair₁ pair₂ with
  | nil => simpa [applyAttractiveSchedule] using hagree
  | cons op operations ih =>
      rw [applyAttractiveSchedule, List.foldl_cons,
        applyAttractiveSchedule, List.foldl_cons]
      exact ih _ _ (applyAttractiveOperation_preserves_agreement
        vertices op pair₁ pair₂ hagree)

/-- A graphical operation is inert on a prescribed set of observed
vertices.  A flow is inert only at zero elapsed time, while either kind of
reset is inert when its hyperedge misses every observed vertex. -/
def AttractiveOperation.InertOn (vertices : Set V) :
    AttractiveOperation V → Prop
  | .flow gap => gap = 0
  | .commonReset edge => ∀ u ∈ vertices, u ∉ edge
  | .lowerReset edge => ∀ u ∈ vertices, u ∉ edge

/-- An operation inert on the observed vertices leaves both coupled age
coordinates unchanged there. -/
theorem applyAttractiveOperation_agrees_of_inert
    (vertices : Set V) (op : AttractiveOperation V)
    (pair : (V → ℝ) × (V → ℝ)) (hop : op.InertOn vertices) :
    AgePairsAgreeOn vertices (applyAttractiveOperation op pair) pair := by
  intro u hu
  cases op with
  | flow gap =>
      subst gap
      simp [applyAttractiveOperation]
  | commonReset edge =>
      have hue : u ∉ edge := hop u hu
      simp [applyAttractiveOperation, resetEdge, hue]
  | lowerReset edge =>
      have hue : u ∉ edge := hop u hu
      simp [applyAttractiveOperation, resetEdge, hue]

/-- Two graphical operations are observationally equivalent on a vertex
set if they are literally equal, or if both are inert there.  The second
case permits completely different remote reset edges and reset types. -/
def AttractiveOperationsAgreeOn (vertices : Set V)
    (op₁ op₂ : AttractiveOperation V) : Prop :=
  op₁ = op₂ ∨ (op₁.InertOn vertices ∧ op₂.InertOn vertices)

theorem applyAttractiveOperation_preserves_schedule_agreement
    (vertices : Set V) (op₁ op₂ : AttractiveOperation V)
    (pair₁ pair₂ : (V → ℝ) × (V → ℝ))
    (hpairs : AgePairsAgreeOn vertices pair₁ pair₂)
    (hops : AttractiveOperationsAgreeOn vertices op₁ op₂) :
    AgePairsAgreeOn vertices (applyAttractiveOperation op₁ pair₁)
      (applyAttractiveOperation op₂ pair₂) := by
  rcases hops with rfl | ⟨hop₁, hop₂⟩
  · exact applyAttractiveOperation_preserves_agreement vertices op₁ pair₁ pair₂
      hpairs
  · have hleft := applyAttractiveOperation_agrees_of_inert vertices op₁ pair₁ hop₁
    have hright := applyAttractiveOperation_agrees_of_inert vertices op₂ pair₂ hop₂
    intro u hu
    have hl := hleft u hu
    have hp := hpairs u hu
    have hr := hright u hu
    exact ⟨hl.1.trans (hp.1.trans hr.1.symm),
      hl.2.trans (hp.2.trans hr.2.symm)⟩

/-- State after the first `n` operations of a countably infinite graphical
schedule.  This recursion is the deterministic projective-limit skeleton. -/
def applyInfiniteAttractiveSchedule
    (operations : ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) :
    ℕ → (V → ℝ) × (V → ℝ)
  | 0 => initial
  | n + 1 => applyAttractiveOperation (operations n)
      (applyInfiniteAttractiveSchedule operations initial n)

@[simp] theorem applyInfiniteAttractiveSchedule_zero
    (operations : ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) :
    applyInfiniteAttractiveSchedule operations initial 0 = initial := rfl

@[simp] theorem applyInfiniteAttractiveSchedule_succ
    (operations : ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (n : ℕ) :
    applyInfiniteAttractiveSchedule operations initial (n + 1) =
      applyAttractiveOperation (operations n)
        (applyInfiniteAttractiveSchedule operations initial n) := rfl

/-- Every finite prefix of a countably infinite valid schedule preserves the
coordinatewise attractive order. -/
theorem applyInfiniteAttractiveSchedule_preserves_order
    (operations : ℕ → AttractiveOperation V)
    (hoperations : ∀ n, (operations n).Valid)
    (initial : (V → ℝ) × (V → ℝ))
    (hinitial : OrderedNonnegativePair initial) :
    ∀ n, OrderedNonnegativePair
      (applyInfiniteAttractiveSchedule operations initial n) := by
  intro n
  induction n with
  | zero => exact hinitial
  | succ n ih =>
      exact applyAttractiveOperation_preserves_order (operations n)
        (applyInfiniteAttractiveSchedule operations initial n)
        (hoperations n) ih

/-- Countable graphical evolution is local and projectively consistent: two
initial configurations that agree on a vertex set continue to agree there at
every finite operation index. -/
theorem applyInfiniteAttractiveSchedule_preserves_agreement
    (vertices : Set V) (operations : ℕ → AttractiveOperation V)
    (initial₁ initial₂ : (V → ℝ) × (V → ℝ))
    (hinitial : AgePairsAgreeOn vertices initial₁ initial₂) :
    ∀ n, AgePairsAgreeOn vertices
      (applyInfiniteAttractiveSchedule operations initial₁ n)
      (applyInfiniteAttractiveSchedule operations initial₂ n) := by
  intro n
  induction n with
  | zero => exact hinitial
  | succ n ih =>
      exact applyAttractiveOperation_preserves_agreement vertices (operations n)
        (applyInfiniteAttractiveSchedule operations initial₁ n)
        (applyInfiniteAttractiveSchedule operations initial₂ n) ih

/-- Projective locality for differing countable schedules: if corresponding
operations are observationally equivalent on a vertex set through index
`n`, then the two finite-prefix evolutions agree on that set at index `n`.
In particular, arbitrary resets outside a finite observation window are
invisible inside the window. -/
theorem applyInfiniteAttractiveSchedule_preserves_schedule_agreement
    (vertices : Set V)
    (operations₁ operations₂ : ℕ → AttractiveOperation V)
    (initial₁ initial₂ : (V → ℝ) × (V → ℝ))
    (hinitial : AgePairsAgreeOn vertices initial₁ initial₂) :
    ∀ n, (∀ k < n,
      AttractiveOperationsAgreeOn vertices (operations₁ k) (operations₂ k)) →
      AgePairsAgreeOn vertices
        (applyInfiniteAttractiveSchedule operations₁ initial₁ n)
        (applyInfiniteAttractiveSchedule operations₂ initial₂ n) := by
  intro n
  induction n with
  | zero =>
      intro _hops
      exact hinitial
  | succ n ih =>
      intro hops
      rw [applyInfiniteAttractiveSchedule_succ,
        applyInfiniteAttractiveSchedule_succ]
      apply applyAttractiveOperation_preserves_schedule_agreement vertices
      · exact ih fun k hk ↦ hops k (hk.trans (Nat.lt_succ_self n))
      · exact hops n (Nat.lt_succ_self n)

/-- Exact prefix/restart consistency: evolving for `n + k` operations is the
same as evolving for `n`, then restarting with the shifted schedule for `k`
more operations. -/
theorem applyInfiniteAttractiveSchedule_add
    (operations : ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (n k : ℕ) :
    applyInfiniteAttractiveSchedule operations initial (n + k) =
      applyInfiniteAttractiveSchedule (fun j => operations (n + j))
        (applyInfiniteAttractiveSchedule operations initial n) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, applyInfiniteAttractiveSchedule_succ,
        applyInfiniteAttractiveSchedule_succ, ih]

theorem applyInfiniteAttractiveSchedule_prefix_unique
    (operations₁ operations₂ : ℕ → AttractiveOperation V)
    (initial : (V → ℝ) × (V → ℝ)) (n : ℕ)
    (hprefix : ∀ k, k < n → operations₁ k = operations₂ k) :
    applyInfiniteAttractiveSchedule operations₁ initial n =
      applyInfiniteAttractiveSchedule operations₂ initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [applyInfiniteAttractiveSchedule_succ,
        applyInfiniteAttractiveSchedule_succ,
        ih (fun k hk => hprefix k (hk.trans_le (Nat.le_succ n))),
        hprefix n (Nat.lt_succ_self n)]

/-! ## Probability law for a countable family of graphical clocks -/

/-- Independent exponential clock sequences indexed by a possibly infinite
edge type.  The outer product makes different edges independent; the inner
product supplies the successive clocks of each edge. -/
noncomputable def infiniteEdgeClockLaw {E : Type*}
    (rate : E → ℝ) : Measure (E → ℕ → ℝ) :=
  Measure.infinitePi fun edge : E =>
    Measure.infinitePi fun _ : ℕ => expMeasure (rate edge)

theorem infiniteEdgeClockLaw_isProbability {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) :
    IsProbabilityMeasure (infiniteEdgeClockLaw rate) := by
  letI (edge : E) : IsProbabilityMeasure (expMeasure (rate edge)) :=
    isProbabilityMeasure_expMeasure (hrate edge)
  letI (edge : E) : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ => expMeasure (rate edge)) := inferInstance
  unfold infiniteEdgeClockLaw
  infer_instance

/-- The complete clock sequence of each fixed edge has exactly the canonical
independent product-exponential law with that edge's rate. -/
theorem infiniteEdgeClockLaw_map_edge {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (edge : E) :
    (infiniteEdgeClockLaw rate).map (fun clock => clock edge) =
      Measure.infinitePi (fun _ : ℕ => expMeasure (rate edge)) := by
  letI (e : E) : IsProbabilityMeasure (expMeasure (rate e)) :=
    isProbabilityMeasure_expMeasure (hrate e)
  let family : E → Measure (ℕ → ℝ) := fun e =>
    Measure.infinitePi fun _ : ℕ => expMeasure (rate e)
  simpa [infiniteEdgeClockLaw, family] using
    (Measure.infinitePi_map_eval family edge)

/-- Every individual clock coordinate has its prescribed exponential law. -/
theorem infiniteEdgeClockLaw_map_clock {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (edge : E) (n : ℕ) :
    (infiniteEdgeClockLaw rate).map (fun clock => clock edge n) =
      expMeasure (rate edge) := by
  letI (e : E) : IsProbabilityMeasure (expMeasure (rate e)) :=
    isProbabilityMeasure_expMeasure (hrate e)
  let family : E → Measure (ℕ → ℝ) := fun e =>
    Measure.infinitePi fun _ : ℕ => expMeasure (rate e)
  have hedge : MeasurePreserving (fun clock : E → ℕ → ℝ => clock edge)
      (Measure.infinitePi family) (family edge) :=
    measurePreserving_eval_infinitePi family edge
  have hn : MeasurePreserving (fun gap : ℕ → ℝ => gap n)
      (family edge) (expMeasure (rate edge)) := by
    simpa [family] using
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ => expMeasure (rate edge)) n)
  simpa [infiniteEdgeClockLaw, family, Function.comp_def] using
    (hn.comp hedge).map_eq

/-- Exact probability that a prescribed edge has rung by a nonnegative
horizon. -/
theorem infiniteEdgeClockLaw_firstRing_measure {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (edge : E) (T : ℝ) (hT : 0 ≤ T) :
    (infiniteEdgeClockLaw rate) {clock | clock edge 0 ≤ T} =
      ENNReal.ofReal (1 - Real.exp (-(rate edge * T))) := by
  letI : IsProbabilityMeasure (expMeasure (rate edge)) :=
    isProbabilityMeasure_expMeasure (hrate edge)
  have hmap := infiniteEdgeClockLaw_map_clock rate hrate edge 0
  have hmeas : Measurable (fun clock : E → ℕ → ℝ => clock edge 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply edge)
  calc
    (infiniteEdgeClockLaw rate) {clock | clock edge 0 ≤ T} =
        ((infiniteEdgeClockLaw rate).map
          (fun clock => clock edge 0)) (Set.Iic T) := by
      rw [Measure.map_apply hmeas measurableSet_Iic]
      rfl
    _ = expMeasure (rate edge) (Set.Iic T) := by rw [hmap]
    _ = ENNReal.ofReal (1 - Real.exp (-(rate edge * T))) := by
      rw [← ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top (expMeasure (rate edge)) (Set.Iic T))
        ENNReal.ofReal_ne_top]
      change (expMeasure (rate edge)).real (Set.Iic T) =
        (ENNReal.ofReal (1 - Real.exp (-(rate edge * T)))).toReal
      rw [← cdf_eq_real, cdf_expMeasure_eq (hrate edge)]
      simp only [hT, ↓reduceIte]
      rw [ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (hrate edge).le hT)))

/-- Finite restrictions of the countable edge-clock law are exactly the
finite product of the corresponding complete edge-clock laws.  This is the
projective-consistency statement needed by finite-volume approximations. -/
theorem infiniteEdgeClockLaw_map_restrict {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (edges : Finset E) :
    (infiniteEdgeClockLaw rate).map edges.restrict =
      Measure.pi (fun edge : edges =>
        Measure.infinitePi (fun _ : ℕ => expMeasure (rate edge))) := by
  letI (edge : E) : IsProbabilityMeasure (expMeasure (rate edge)) :=
    isProbabilityMeasure_expMeasure (hrate edge)
  let family : E → Measure (ℕ → ℝ) := fun edge =>
    Measure.infinitePi (fun _ : ℕ => expMeasure (rate edge))
  simpa [infiniteEdgeClockLaw, family] using
    (Measure.infinitePi_map_restrict (μ := family) (I := edges))

/-- The complete clock sequences attached to distinct edges are mutually
independent under the infinite graphical-clock law. -/
theorem infiniteEdgeClockLaw_edges_independent {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) :
    iIndepFun (fun edge (clock : E → ℕ → ℝ) => clock edge)
      (infiniteEdgeClockLaw rate) := by
  letI (edge : E) : IsProbabilityMeasure (expMeasure (rate edge)) :=
    isProbabilityMeasure_expMeasure (hrate edge)
  letI (edge : E) : IsProbabilityMeasure
      (Measure.infinitePi (fun _ : ℕ => expMeasure (rate edge))) :=
    inferInstance
  unfold infiniteEdgeClockLaw
  exact iIndepFun_infinitePi (X := fun _ sequence => sequence)
    (fun _ => measurable_id)

/-- More strongly, all individual exponential thresholds indexed by an
edge and its local candidate number are mutually independent. -/
theorem infiniteEdgeClockLaw_all_clocks_independent {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) :
    iIndepFun
      (fun index : E × ℕ =>
        fun clock : E → ℕ → ℝ => clock index.1 index.2)
      (infiniteEdgeClockLaw rate) := by
  let μ : E → ℕ → Measure ℝ := fun edge _ => expMeasure (rate edge)
  have hprob : ∀ edge n, IsProbabilityMeasure (μ edge n) := by
    intro edge n
    dsimp [μ]
    exact isProbabilityMeasure_expMeasure (hrate edge)
  change iIndepFun
    (fun index : E × ℕ =>
      fun clock : E → ℕ → ℝ => clock index.1 index.2)
    (Measure.infinitePi (fun edge => Measure.infinitePi (μ edge)))
  exact @iIndepFun_uncurry_infinitePi'
    E ℕ (fun _ _ => ℝ) _ (fun _ _ => ℝ) _
    (fun _ _ x => x) μ hprob (fun _ _ => measurable_id)

/-- Adding an independent real random variable to an atomless one preserves
atomlessness.  This elementary product-measure lemma is used below to show
that every positive cumulative exponential-clock time has a continuous law. -/
theorem noAtoms_map_add_of_indepFun_right
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y μ) [NoAtoms (μ.map Y)] :
    NoAtoms (μ.map fun ω => X ω + Y ω) := by
  refine ⟨?_⟩
  intro z
  let diagonalSum : Set (ℝ × ℝ) := {p | p.1 + p.2 = z}
  have hset : MeasurableSet diagonalSum := by
    change MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' {z})
    exact (measurable_fst.add measurable_snd) (measurableSet_singleton z)
  have hpair :=
    hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [Measure.map_apply (hX.add hY) (measurableSet_singleton z)]
  change μ ((fun ω => (X ω, Y ω)) ⁻¹' diagonalSum) = 0
  rw [← Measure.map_apply (hX.prodMk hY) hset, hpair,
    Measure.prod_apply hset]
  have hsection (x : ℝ) : {y : ℝ | x + y = z} = {z - x} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [show ∀ x : ℝ,
      Prod.mk x ⁻¹' diagonalSum = {y : ℝ | x + y = z} by
    intro x
    rfl, hsection]
  simp

/-- Independent real random variables cannot agree with positive probability
when the second marginal is atomless. -/
theorem ae_ne_of_indepFun_of_map_noAtoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y μ) [NoAtoms (μ.map Y)] :
    ∀ᵐ ω ∂μ, X ω ≠ Y ω := by
  rw [ae_iff]
  have hdiag : MeasurableSet (Set.diagonal ℝ) := measurableSet_diagonal
  have hpair :=
    hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have heq :
      {ω | ¬X ω ≠ Y ω} =
        (fun ω => (X ω, Y ω)) ⁻¹' Set.diagonal ℝ := by
    ext ω
    simp [Set.mem_diagonal_iff]
  rw [heq, ← Measure.map_apply (hX.prodMk hY) hdiag, hpair,
    Measure.prod_apply hdiag]
  have hsection (x : ℝ) : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_diagonal_iff,
      Set.mem_singleton_iff]
    exact eq_comm
  simp_rw [hsection]
  simp

/-- Every positive cumulative candidate time of an i.i.d. exponential clock
sequence has an atomless law.  Index zero is intentionally excluded because
`candidateTime gap 0 = 0` deterministically. -/
theorem candidateTime_map_noAtoms (r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : n ≠ 0) :
    NoAtoms
      ((Measure.infinitePi (fun _ : ℕ => expMeasure r)).map
        (fun gap => candidateTime gap n)) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure r)
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hcoords :
      iIndepFun (fun i (gap : ℕ → ℝ) => gap i) P :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hindep :
      IndepFun
        (fun gap : ℕ → ℝ => candidateTime gap k)
        (fun gap : ℕ → ℝ => gap k) P := by
    have h := hcoords.indepFun_finsetSum_of_notMem
      (s := Finset.range k) (i := k)
      (fun i => measurable_pi_apply i) (by simp)
    have heq :
        (∑ j ∈ Finset.range k, (fun gap : ℕ → ℝ => gap j)) =
          fun gap : ℕ → ℝ => ∑ j ∈ Finset.range k, gap j := by
      funext gap
      simp
    rw [heq] at h
    simpa only [candidateTime] using h
  have hmap :
      P.map (fun gap : ℕ → ℝ => gap k) = expMeasure r := by
    simpa [P] using
      (Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure r) k)
  haveI : NoAtoms (expMeasure r) := by
    unfold expMeasure gammaMeasure
    infer_instance
  letI : NoAtoms (P.map (fun gap : ℕ → ℝ => gap k)) :=
    hmap.symm ▸ inferInstance
  simpa [P, candidateTime_succ] using
    noAtoms_map_add_of_indepFun_right P
      (fun gap : ℕ → ℝ => candidateTime gap k)
      (fun gap : ℕ → ℝ => gap k)
      (Finset.measurable_fun_sum (Finset.range k)
        fun i _ => measurable_pi_apply i)
      (measurable_pi_apply k) hindep

/-- The positive candidate time of one prescribed edge is atomless under the
full countable edge-clock law. -/
theorem infiniteEdgeClockLaw_candidateTime_map_noAtoms
    {E : Type*} (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (edge : E) (n : ℕ) (hn : n ≠ 0) :
    NoAtoms
      ((infiniteEdgeClockLaw rate).map
        (fun clock => candidateTime (clock edge) n)) := by
  have hmap := infiniteEdgeClockLaw_map_edge rate hrate edge
  have hcandidate :
      Measurable (fun gap : ℕ → ℝ => candidateTime gap n) :=
    Finset.measurable_fun_sum (Finset.range n)
      fun i _ => measurable_pi_apply i
  have hedge :
      Measurable (fun clock : E → ℕ → ℝ => clock edge) :=
    measurable_pi_apply edge
  change NoAtoms
    ((infiniteEdgeClockLaw rate).map
      ((fun gap : ℕ → ℝ => candidateTime gap n) ∘
        fun clock : E → ℕ → ℝ => clock edge))
  rw [← Measure.map_map hcandidate hedge, hmap]
  exact candidateTime_map_noAtoms (rate edge) (hrate edge) n hn

/-- Positive candidate times belonging to distinct edges are almost surely
different.  The complete sequences are independent across edges, while the
right candidate-time marginal is atomless. -/
theorem ae_infiniteEdgeClockLaw_cross_edge_candidateTimes_ne
    {E : Type*} (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    {leftEdge rightEdge : E} (hedges : leftEdge ≠ rightEdge)
    (leftIndex rightIndex : ℕ) (hright : rightIndex ≠ 0) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      candidateTime (clock leftEdge) leftIndex ≠
        candidateTime (clock rightEdge) rightIndex := by
  letI : IsProbabilityMeasure (infiniteEdgeClockLaw rate) :=
    infiniteEdgeClockLaw_isProbability rate hrate
  have hcandidate (n : ℕ) :
      Measurable (fun gap : ℕ → ℝ => candidateTime gap n) :=
    Finset.measurable_fun_sum (Finset.range n)
      fun i _ => measurable_pi_apply i
  have hindepEdges :=
    (infiniteEdgeClockLaw_edges_independent rate hrate).indepFun hedges
  have hindep := hindepEdges.comp
    (hcandidate leftIndex) (hcandidate rightIndex)
  letI : NoAtoms
      ((infiniteEdgeClockLaw rate).map
        (fun clock => candidateTime (clock rightEdge) rightIndex)) :=
    infiniteEdgeClockLaw_candidateTime_map_noAtoms
      rate hrate rightEdge rightIndex hright
  exact ae_ne_of_indepFun_of_map_noAtoms
    (infiniteEdgeClockLaw rate)
    (fun clock => candidateTime (clock leftEdge) leftIndex)
    (fun clock => candidateTime (clock rightEdge) rightIndex)
    ((hcandidate leftIndex).comp (measurable_pi_apply leftEdge))
    ((hcandidate rightIndex).comp (measurable_pi_apply rightEdge))
    hindep

/-- Every fixed edge has strictly increasing, locally finite candidate times
under the countable graphical-clock law. -/
theorem ae_infiniteEdgeClockLaw_edge_regular {E : Type*}
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (edge : E) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      (
      StrictMono (candidateTime (clock edge)) ∧
        ∀ T : ℝ, (candidateIndicesUpTo (clock edge) T).Finite) := by
  letI (e : E) : IsProbabilityMeasure (expMeasure (rate e)) :=
    isProbabilityMeasure_expMeasure (hrate e)
  let family : E → Measure (ℕ → ℝ) := fun e =>
    Measure.infinitePi fun _ : ℕ => expMeasure (rate e)
  have hedge :=
    (measurePreserving_eval_infinitePi family edge).quasiMeasurePreserving.tendsto_ae
      (ae_exponential_candidate_clock_regular (rate edge) (hrate edge))
  change ∀ᵐ clock ∂Measure.infinitePi family,
    StrictMono (candidateTime (clock edge)) ∧
      ∀ T : ℝ, (candidateIndicesUpTo (clock edge) T).Finite
  exact hedge

/-- For a countable edge family, all edge clocks are simultaneously regular
almost surely.  This is the probability-law layer missing from the earlier
deterministic countable schedule construction. -/
theorem ae_infiniteEdgeClockLaw_all_regular {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      (
      ∀ edge,
        StrictMono (candidateTime (clock edge)) ∧
          ∀ T : ℝ, (candidateIndicesUpTo (clock edge) T).Finite) := by
  exact ae_all_iff.2 fun edge =>
    ae_infiniteEdgeClockLaw_edge_regular rate hrate edge

/-- Simultaneously for every pair of distinct positive labels, the countable
independent exponential-clock family has no timestamp ties.  Same-edge labels
are separated by strict monotonicity; different-edge labels are separated by
independence and atomlessness, with countability allowing all pairs to be
intersected in one probability-one event. -/
theorem ae_infiniteEdgeClockLaw_positive_candidateTimes_pairwise_ne
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ left right : E × ℕ,
        left.2 ≠ 0 → right.2 ≠ 0 → left ≠ right →
          candidateTime (clock left.1) left.2 ≠
            candidateTime (clock right.1) right.2 := by
  have hcross :
      ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
        ∀ left right : E × ℕ,
          left.2 ≠ 0 → right.2 ≠ 0 → left.1 ≠ right.1 →
            candidateTime (clock left.1) left.2 ≠
              candidateTime (clock right.1) right.2 := by
    exact ae_all_iff.2 fun left =>
      ae_all_iff.2 fun right => by
        by_cases hedges : left.1 = right.1
        · exact Filter.Eventually.of_forall fun _ _ _ hdifferent =>
            (hdifferent hedges).elim
        · by_cases hright : right.2 = 0
          · exact Filter.Eventually.of_forall fun _ _ hpositive _ =>
              (hpositive hright).elim
          · filter_upwards [
              ae_infiniteEdgeClockLaw_cross_edge_candidateTimes_ne
                rate hrate hedges left.2 right.2 hright] with clock hne
            exact fun _ _ _ => hne
  filter_upwards [
    ae_infiniteEdgeClockLaw_all_regular rate hrate,
    hcross] with clock hregular hcrossClock
  intro left right hleft hright hlabels
  by_cases hedges : left.1 = right.1
  · have hindices : left.2 ≠ right.2 := by
      intro hindices
      apply hlabels
      exact Prod.ext hedges hindices
    intro htimes
    apply hindices
    apply (hregular left.1).1.injective
    simpa [hedges] using htimes
  · exact hcrossClock left right hleft hright hedges

/-- Candidate labels seen by one vertex before time `T`, when its incident
edge set is finite. -/
def incidentCandidatesUpTo {E : Type*} (clock : E → ℕ → ℝ)
    (incident : Finset E) (T : ℝ) : Set (E × ℕ) :=
  ⋃ edge ∈ (incident : Set E),
    (fun n => (edge, n)) '' candidateIndicesUpTo (clock edge) T

/-- A finite union of locally finite edge clocks is vertex-locally finite.
This is the pathwise scheduling criterion needed by locally finite infinite
hypergraphs. -/
theorem incidentCandidatesUpTo_finite_of_edge_regular {E : Type*}
    (clock : E → ℕ → ℝ) (incident : Finset E) (T : ℝ)
    (hregular : ∀ edge,
      ∀ horizon : ℝ, (candidateIndicesUpTo (clock edge) horizon).Finite) :
    (incidentCandidatesUpTo clock incident T).Finite := by
  unfold incidentCandidatesUpTo
  apply incident.finite_toSet.biUnion
  intro edge _hedge
  exact (hregular edge T).image fun n => (edge, n)

/-- Under the countable product clock law, every prescribed finite incident
edge neighborhood has only finitely many candidates before every finite
horizon, simultaneously for all vertices. -/
theorem ae_infiniteEdgeClockLaw_incident_locallyFinite
    {E U : Type*} [Countable E] [Countable U]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (incident : U → Finset E) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ vertex horizon,
        (incidentCandidatesUpTo clock (incident vertex) horizon).Finite := by
  filter_upwards [ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hclock
  intro vertex horizon
  exact incidentCandidatesUpTo_finite_of_edge_regular clock (incident vertex)
    horizon fun edge T => (hclock edge).2 T

/-! ## Global local finiteness under summable activation -/

/-- Positive candidate indices occurring no later than `T`.  Index zero is
excluded because `candidateTime gap 0 = 0` is the deterministic initial
timestamp, not a clock ring. -/
def positiveCandidateIndicesUpTo (gap : ℕ → ℝ) (T : ℝ) : Set ℕ :=
  {n | n ≠ 0 ∧ candidateTime gap n ≤ T}

/-- All positive candidate labels in a countable graphical construction up
to time `T`. -/
def globalPositiveCandidatesUpTo {E : Type*} (clock : E → ℕ → ℝ)
    (T : ℝ) : Set (E × ℕ) :=
  ⋃ edge : E,
    (fun n => (edge, n)) '' positiveCandidateIndicesUpTo (clock edge) T

theorem positiveCandidateIndicesUpTo_finite_of_regular
    (gap : ℕ → ℝ) (T : ℝ)
    (hregular : (candidateIndicesUpTo gap T).Finite) :
    (positiveCandidateIndicesUpTo gap T).Finite := by
  exact hregular.subset fun n hn => hn.2

/-- Pathwise finite-activation criterion: finitely many active edges, each
with a locally finite clock, give finitely many total positive candidates. -/
theorem globalPositiveCandidatesUpTo_finite_of_activeEdges
    {E : Type*} (clock : E → ℕ → ℝ) (T : ℝ)
    (hactive : {edge : E |
      (positiveCandidateIndicesUpTo (clock edge) T).Nonempty}.Finite)
    (hregular : ∀ edge,
      (candidateIndicesUpTo (clock edge) T).Finite) :
    (globalPositiveCandidatesUpTo clock T).Finite := by
  unfold globalPositiveCandidatesUpTo
  have heq :
      (⋃ edge : E,
        (fun n => (edge, n)) '' positiveCandidateIndicesUpTo (clock edge) T) =
      ⋃ edge ∈ {edge : E |
          (positiveCandidateIndicesUpTo (clock edge) T).Nonempty},
        (fun n => (edge, n)) '' positiveCandidateIndicesUpTo (clock edge) T := by
    ext candidate
    constructor
    · simp only [Set.mem_iUnion]
      rintro ⟨edge, n, hn, rfl⟩
      exact ⟨edge, ⟨n, hn⟩, n, hn, rfl⟩
    · simp only [Set.mem_iUnion]
      rintro ⟨edge, _hedge, n, hn, rfl⟩
      exact ⟨edge, n, hn, rfl⟩
  rw [heq]
  refine hactive.biUnion ?_
  intro edge hedge
  exact (positiveCandidateIndicesUpTo_finite_of_regular
    (clock edge) T (hregular edge)).image fun n => (edge, n)

/-- If candidate timestamps increase strictly, every edge active by `T` has
already had its first exponential gap by `T`. -/
theorem activeEdges_subset_firstRingEdges
    {E : Type*} (clock : E → ℕ → ℝ) (T : ℝ)
    (hmono : ∀ edge, StrictMono (candidateTime (clock edge))) :
    {edge : E | (positiveCandidateIndicesUpTo (clock edge) T).Nonempty} ⊆
      {edge : E | clock edge 0 ≤ T} := by
  intro edge hedge
  obtain ⟨n, hn0, hnT⟩ := hedge
  have hOneLe : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have htime := (hmono edge).monotone hOneLe
  have hfirst : clock edge 0 ≤ candidateTime (clock edge) n := by
    simpa [candidateTime] using htime
  exact hfirst.trans hnT

/-- A finite set of first rings, together with regular edge clocks, is a
pathwise sufficient condition for global local finiteness. -/
theorem globalPositiveCandidatesUpTo_finite_of_firstRings
    {E : Type*} (clock : E → ℕ → ℝ) (T : ℝ)
    (hfirst : {edge : E | clock edge 0 ≤ T}.Finite)
    (hregular : ∀ edge,
      StrictMono (candidateTime (clock edge)) ∧
        (candidateIndicesUpTo (clock edge) T).Finite) :
    (globalPositiveCandidatesUpTo clock T).Finite := by
  apply globalPositiveCandidatesUpTo_finite_of_activeEdges clock T
  · exact hfirst.subset
      (activeEdges_subset_firstRingEdges clock T fun edge => (hregular edge).1)
  · exact fun edge => (hregular edge).2

/-- First Borel--Cantelli converts summability of edge-activation
probabilities into almost-sure global local finiteness.  No independence is
needed for this direction. -/
theorem ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableActivation
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (T : ℝ)
    (hsummable :
      (∑' edge : E,
        (infiniteEdgeClockLaw rate)
          {clock | (positiveCandidateIndicesUpTo (clock edge) T).Nonempty}) ≠ ∞) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      (globalPositiveCandidatesUpTo clock T).Finite := by
  have hactive :
      ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
        {edge : E |
          (positiveCandidateIndicesUpTo (clock edge) T).Nonempty}.Finite :=
    MeasureTheory.ae_finite_setOf_mem hsummable
  filter_upwards [hactive,
    ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hfinite hregular
  exact globalPositiveCandidatesUpTo_finite_of_activeEdges clock T hfinite
    fun edge => (hregular edge).2 T

/-- A more concrete Borel--Cantelli criterion using only the first clock of
each edge.  Later clocks need no separate summability assumption. -/
theorem ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableFirstRings
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge) (T : ℝ)
    (hsummable :
      (∑' edge : E,
        (infiniteEdgeClockLaw rate) {clock | clock edge 0 ≤ T}) ≠ ∞) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      (globalPositiveCandidatesUpTo clock T).Finite := by
  have hfirst :
      ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
        {edge : E | clock edge 0 ≤ T}.Finite :=
    MeasureTheory.ae_finite_setOf_mem hsummable
  filter_upwards [hfirst,
    ae_infiniteEdgeClockLaw_all_regular rate hrate] with clock hfinite hregular
  exact globalPositiveCandidatesUpTo_finite_of_firstRings clock T hfinite
    fun edge => ⟨(hregular edge).1, (hregular edge).2 T⟩

/-- Summable edge rates imply summable probabilities of a first ring before
any fixed nonnegative horizon. -/
theorem infiniteEdgeClockLaw_firstRings_tsum_ne_top_of_summableRates
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate) (T : ℝ) (hT : 0 ≤ T) :
    (∑' edge : E,
      (infiniteEdgeClockLaw rate) {clock | clock edge 0 ≤ T}) ≠ ∞ := by
  have hmajorant : ∀ edge : E,
      (infiniteEdgeClockLaw rate) {clock | clock edge 0 ≤ T} ≤
        ENNReal.ofReal (rate edge * T) := by
    intro edge
    rw [infiniteEdgeClockLaw_firstRing_measure rate hrate edge T hT]
    apply ENNReal.ofReal_le_ofReal
    have hexp := Real.one_sub_le_exp_neg (rate edge * T)
    linarith
  have hsumT : Summable (fun edge : E => rate edge * T) :=
    Summable.mul_right T hrateSummable
  exact ne_top_of_le_ne_top hsumT.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum hmajorant)

/-- Under summable positive edge rates, all genuine candidates before a
fixed nonnegative horizon form an almost surely finite set. -/
theorem ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      (globalPositiveCandidatesUpTo clock T).Finite :=
  ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableFirstRings
    rate hrate T
      (infiniteEdgeClockLaw_firstRings_tsum_ne_top_of_summableRates
        rate hrate hrateSummable T hT)

/-- Summability gives one probability-one event on which the global
candidate set is finite at every real horizon, not merely at one prescribed
time.  Countably many natural horizons suffice by monotonicity. -/
theorem ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_all_horizons
    {E : Type*} [Countable E]
    (rate : E → ℝ) (hrate : ∀ edge, 0 < rate edge)
    (hrateSummable : Summable rate) :
    ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
      ∀ T : ℝ, (globalPositiveCandidatesUpTo clock T).Finite := by
  have hnaturals :
      ∀ᵐ clock ∂infiniteEdgeClockLaw rate,
        ∀ n : ℕ,
          (globalPositiveCandidatesUpTo clock (n : ℝ)).Finite :=
    ae_all_iff.2 fun n =>
      ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_of_summableRates
        rate hrate hrateSummable n (Nat.cast_nonneg n)
  filter_upwards [hnaturals] with clock hfinite
  intro T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  apply (hfinite n).subset
  intro label hlabel
  simp only [globalPositiveCandidatesUpTo, Set.mem_iUnion,
    Set.mem_image, positiveCandidateIndicesUpTo,
    Set.mem_setOf_eq] at hlabel ⊢
  rcases hlabel with ⟨edge, index, hpositive, rfl⟩
  exact ⟨edge, index, ⟨hpositive.1, hpositive.2.trans hn⟩, rfl⟩

end Renewal.FinitePDMP
