import Mathlib

/-!
# Packet Efron--Stein inequalities

This file proves the product-probability inequalities used for the
innovation packets in the manuscript.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.PacketEfronStein

universe u

private theorem integral_prod_fst
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → ℝ} (hf : Integrable f μ) :
    ∫ z, f z.1 ∂μ.prod ν = ∫ x, f x ∂μ := by
  rw [integral_prod _ (hf.comp_fst ν)]
  simp

private theorem integral_prod_snd
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : B → ℝ} (hf : Integrable f ν) :
    ∫ z, f z.2 ∂μ.prod ν = ∫ y, f y ∂ν := by
  rw [integral_prod _ (hf.comp_snd μ)]
  simp

/-- The independent-copy identity for variance. -/
theorem two_mul_variance_eq_integral_sq_sub
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : MemLp f 2 μ) :
    2 * Var[f; μ] =
      ∫ z : A × A, (f z.1 - f z.2) ^ 2 ∂μ.prod μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hprod : Integrable (fun z : A × A => (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
    have hfst : MemLp (fun z : A × A => f z.1) 2 (μ.prod μ) :=
      hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hsnd : MemLp (fun z : A × A => f z.2) 2 (μ.prod μ) :=
      hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    exact (hfst.sub hsnd).integrable_sq
  rw [variance_eq_sub hf, integral_prod _ hprod]
  have hslice (x : A) :
      Integrable (fun y => (f x - f y) ^ 2) μ := by
    exact ((memLp_const (f x)).sub hf).integrable_sq
  have hinner (x : A) :
      (∫ y, (f x - f y) ^ 2 ∂μ) =
        f x ^ 2 - 2 * f x * (∫ y, f y ∂μ) + ∫ y, f y ^ 2 ∂μ := by
    calc
      (∫ y, (f x - f y) ^ 2 ∂μ) =
          ∫ y, (f x ^ 2 - (2 * f x) * f y) + f y ^ 2 ∂μ := by
            congr 1
            funext y
            ring
      _ = (∫ y, f x ^ 2 - (2 * f x) * f y ∂μ) +
          ∫ y, f y ^ 2 ∂μ :=
            integral_add ((integrable_const _).sub (hf1.const_mul _)) hf2
      _ = f x ^ 2 - 2 * f x * (∫ y, f y ∂μ) +
          ∫ y, f y ^ 2 ∂μ := by
            rw [integral_sub (integrable_const _) (hf1.const_mul _)]
            simp only [integral_const, probReal_univ, one_smul,
              integral_const_mul]
  simp_rw [hinner]
  calc
    2 * ((∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) =
        (∫ x, f x ^ 2 - (2 * (∫ y, f y ∂μ)) * f x ∂μ) +
          ∫ _ : A, (∫ y, f y ^ 2 ∂μ) ∂μ := by
            rw [integral_sub hf2 (hf1.const_mul _)]
            simp only [integral_const_mul, integral_const,
              probReal_univ, one_smul]
            ring
    _ = ∫ x, (f x ^ 2 - (2 * (∫ y, f y ∂μ)) * f x) +
          (∫ y, f y ^ 2 ∂μ) ∂μ :=
            (integral_add (hf2.sub (hf1.const_mul _))
              (integrable_const _)).symm
    _ = ∫ x, f x ^ 2 - 2 * f x * (∫ y, f y ∂μ) +
        ∫ y, f y ^ 2 ∂μ ∂μ := by
          congr 1
          funext x
          ring

/-- A pairwise oscillation bound controls variance with the sharp
independent-copy factor `1 / 2`. -/
theorem variance_le_half_sq_of_pairwise
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : MemLp f 2 μ) {a : ℝ}
    (ha : 0 ≤ a) (hosc : ∀ x y, |f x - f y| ≤ a) :
    Var[f; μ] ≤ a ^ 2 / 2 := by
  have h2 :
      2 * Var[f; μ] ≤ 2 * (a ^ 2 / 2) := by
    rw [two_mul_variance_eq_integral_sq_sub μ hf]
    have hprod : Integrable
        (fun z : A × A => (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
      have hfst : MemLp (fun z : A × A => f z.1) 2 (μ.prod μ) :=
        hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
      have hsnd : MemLp (fun z : A × A => f z.2) 2 (μ.prod μ) :=
        hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
      exact (hfst.sub hsnd).integrable_sq
    calc
      (∫ z : A × A, (f z.1 - f z.2) ^ 2 ∂μ.prod μ)
          ≤ ∫ _ : A × A, a ^ 2 ∂μ.prod μ := by
            refine integral_mono hprod (integrable_const _) ?_
            intro z
            have hz := (sq_le_sq₀ (abs_nonneg (f z.1 - f z.2)) ha).2
              (hosc z.1 z.2)
            simpa only [sq_abs] using hz
      _ = a ^ 2 := by simp
      _ = 2 * (a ^ 2 / 2) := by ring
  linarith

/-- Total variance for a two-factor product.  It is stated with explicit
`L²` hypotheses so it can also be reused outside the bounded packet proof. -/
theorem variance_prod_decomposition
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : A × B → ℝ}
    (hF : MemLp F 2 (μ.prod ν))
    (hsection : ∀ x, MemLp (fun y => F (x, y)) 2 ν)
    (hmean : MemLp (fun x => ∫ y, F (x, y) ∂ν) 2 μ) :
    Var[F; μ.prod ν] =
      (∫ x, Var[fun y => F (x, y); ν] ∂μ) +
        Var[fun x => ∫ y, F (x, y) ∂ν; μ] := by
  have hF1 : Integrable F (μ.prod ν) := hF.integrable one_le_two
  have hF2 : Integrable (fun z => F z ^ 2) (μ.prod ν) := hF.integrable_sq
  have hmean1 :
      Integrable (fun x => ∫ y, F (x, y) ∂ν) μ :=
    hmean.integrable one_le_two
  have hmean2 :
      Integrable (fun x => (∫ y, F (x, y) ∂ν) ^ 2) μ :=
    hmean.integrable_sq
  rw [variance_eq_sub hF, variance_eq_sub hmean]
  simp_rw [variance_eq_sub (hsection _)]
  simp only [Pi.pow_apply]
  rw [integral_sub hF2.integral_prod_left hmean2]
  rw [← integral_prod F hF1, ← integral_prod (fun z => F z ^ 2) hF2]
  ring

private theorem integral_abs_sub_le_of_pairwise
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {f g : A → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a : ℝ} (ha : ∀ x, |f x - g x| ≤ a) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ a := by
  rw [← integral_sub hf hg]
  calc
    |∫ x, f x - g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : A, a ∂μ := by
      refine integral_mono (hf.sub hg).abs (integrable_const _) ?_
      exact ha
    _ = a := by simp

/-- A nonempty recursively nested packet product.  `PacketSpace B n`
contains `n + 1` packets. -/
def PacketSpace (B : Type u) : ℕ → Type u
  | 0 => B
  | Nat.succ n => B × PacketSpace B n

@[reducible] instance packetMeasurableSpace
    (B : Type u) [MeasurableSpace B] :
    (n : ℕ) → MeasurableSpace (PacketSpace B n)
  | 0 => inferInstanceAs (MeasurableSpace B)
  | Nat.succ n => @Prod.instMeasurableSpace _ _
      inferInstance (packetMeasurableSpace B n)

instance packetSpace_nonempty
    (B : Type u) [hB : Nonempty B] :
    (n : ℕ) → Nonempty (PacketSpace B n)
  | 0 => hB
  | Nat.succ n =>
      let ⟨b⟩ := hB
      let ⟨x⟩ := packetSpace_nonempty B n
      ⟨(b, x)⟩

/-- Product of the listed (not necessarily identical) packet laws. -/
noncomputable def packetMeasure
    {B : Type u} [MeasurableSpace B] :
    (n : ℕ) → (Fin (n + 1) → Measure B) → Measure (PacketSpace B n)
  | 0, μ => μ 0
  | Nat.succ n, μ => (μ 0).prod (packetMeasure n (fun i => μ i.succ))

instance packetMeasure_isProbability
    {B : Type u} [MeasurableSpace B]
    (n : ℕ) (μ : Fin (n + 1) → Measure B)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (packetMeasure n μ) := by
  induction n with
  | zero =>
      simp only [packetMeasure]
      exact hμ 0
  | succ n ih =>
      simp only [packetMeasure]
      letI : IsProbabilityMeasure (μ 0) := hμ 0
      letI : ∀ i : Fin (n + 1), IsProbabilityMeasure (μ i.succ) :=
        fun i => hμ i.succ
      letI : IsProbabilityMeasure (packetMeasure n (fun i => μ i.succ)) :=
        ih (fun i => μ i.succ)
      constructor
      calc
        ((μ 0).prod (packetMeasure n (fun i => μ i.succ))) Set.univ =
            ((μ 0).prod (packetMeasure n (fun i => μ i.succ)))
              (Set.univ ×ˢ Set.univ) :=
                congrArg _ Set.univ_prod_univ.symm
        _ = (μ 0) Set.univ *
            (packetMeasure n (fun i => μ i.succ)) Set.univ :=
              Measure.prod_prod (μ := μ 0)
                (ν := packetMeasure n (fun i => μ i.succ))
                Set.univ Set.univ
        _ = 1 := by simp

/-- Recursive coordinate oscillation bounds on a packet product. -/
def HasPacketOscillation
    {B : Type u} :
    (n : ℕ) → (PacketSpace B n → ℝ) → (Fin (n + 1) → ℝ) → Prop
  | 0, F, a => ∀ b b', |F b - F b'| ≤ a 0
  | Nat.succ n, F, a =>
      (∀ b b' rest, |F (b, rest) - F (b', rest)| ≤ a 0) ∧
      ∀ b, HasPacketOscillation n (fun rest => F (b, rest))
        (fun i => a i.succ)

/-- Telescoping coordinate replacements bounds the total change by the sum
of the packet oscillations. -/
theorem abs_sub_le_sum_oscillations
    {B : Type u} (n : ℕ) {F : PacketSpace B n → ℝ}
    {a : Fin (n + 1) → ℝ}
    (h : HasPacketOscillation n F a) (x y : PacketSpace B n) :
    |F x - F y| ≤ ∑ i, a i := by
  induction n with
  | zero =>
      simpa [Fin.sum_univ_succ] using h x y
  | succ n ih =>
      rcases x with ⟨bx, tx⟩
      rcases y with ⟨b_y, ty⟩
      rcases h with ⟨hhead, htail⟩
      calc
        |F (bx, tx) - F (b_y, ty)| ≤
            |F (bx, tx) - F (b_y, tx)| +
              |F (b_y, tx) - F (b_y, ty)| := by
                calc
                  |F (bx, tx) - F (b_y, ty)| =
                      |(F (bx, tx) - F (b_y, tx)) +
                        (F (b_y, tx) - F (b_y, ty))| := by ring_nf
                  _ ≤ _ := abs_add_le _ _
        _ ≤ a 0 + ∑ i : Fin (n + 1), a i.succ :=
          add_le_add (hhead bx b_y tx) (ih (htail b_y) tx ty)
        _ = ∑ i, a i := (Fin.sum_univ_succ a).symm

private theorem packet_norm_bound
    {B : Type u} (n : ℕ)
    {F : PacketSpace B n → ℝ} {a : Fin (n + 1) → ℝ}
    (hosc : HasPacketOscillation n F a)
    (x₀ x : PacketSpace B n) :
    ‖F x‖ ≤ |F x₀| + ∑ i, |a i| := by
  calc
    ‖F x‖ = |F x| := Real.norm_eq_abs _
    _ ≤ |F x - F x₀| + |F x₀| := by
      calc
        |F x| = |(F x - F x₀) + F x₀| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    _ ≤ (∑ i, |a i|) + |F x₀| := by
      gcongr
      calc
        |F x - F x₀| ≤ ∑ i, a i :=
          abs_sub_le_sum_oscillations n hosc x x₀
        _ ≤ ∑ i, |a i| := by
          gcongr with i
          exact le_abs_self _
    _ = |F x₀| + ∑ i, |a i| := by ac_rfl

private theorem packet_memLp
    {B : Type u} [MeasurableSpace B] [Nonempty B]
    (n : ℕ) (μ : Fin (n + 1) → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)]
    {F : PacketSpace B n → ℝ} {a : Fin (n + 1) → ℝ}
    (hF : StronglyMeasurable F)
    (hosc : HasPacketOscillation n F a) :
    MemLp F 2 (packetMeasure n μ) := by
  let x₀ : PacketSpace B n := Classical.choice inferInstance
  let C : ℝ := |F x₀| + ∑ i, |a i|
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards with x
  exact packet_norm_bound n hosc x₀ x

/-- Efron--Stein for finitely many independent packets.  The packet laws
may differ.  The conclusion is pointwise in any outer conditioning
parameter, so applying it to the corresponding regular conditional laws
gives the conditional version in the manuscript. -/
theorem packet_efron_stein
    {B : Type u} [MeasurableSpace B] [Nonempty B]
    (n : ℕ) (μ : Fin (n + 1) → Measure B)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)]
    {F : PacketSpace B n → ℝ} {a : Fin (n + 1) → ℝ}
    (hF : StronglyMeasurable F)
    (ha : ∀ i, 0 ≤ a i)
    (hosc : HasPacketOscillation n F a) :
    Var[F; packetMeasure n μ] ≤ (∑ i, a i ^ 2) / 2 := by
  induction n with
  | zero =>
      letI : IsProbabilityMeasure (μ 0) := hμ 0
      have hFLp : MemLp F 2 (μ 0) := by
        simpa only [packetMeasure] using
          packet_memLp 0 μ hF hosc
      change Var[F; μ 0] ≤ (∑ i, a i ^ 2) / 2
      convert variance_le_half_sq_of_pairwise (μ 0) hFLp (ha 0) hosc using 1
      simp
  | succ n ih =>
      rcases hosc with ⟨hhead, htailOsc⟩
      let ν : Measure (PacketSpace B n) :=
        packetMeasure n (fun i => μ i.succ)
      letI : IsProbabilityMeasure (μ 0) := hμ 0
      letI : ∀ i : Fin (n + 1), IsProbabilityMeasure (μ i.succ) :=
        fun i => hμ i.succ
      letI : IsProbabilityMeasure ν := by
        dsimp only [ν]
        exact packetMeasure_isProbability n (fun i => μ i.succ)
      have hsectionStrong (b : B) :
          StronglyMeasurable (fun rest => F (b, rest)) := by
        exact hF.comp_measurable measurable_prodMk_left
      have hsectionLp (b : B) :
          MemLp (fun rest => F (b, rest)) 2 ν := by
        dsimp only [ν]
        exact packet_memLp n (fun i => μ i.succ)
          (hsectionStrong b) (htailOsc b)
      have hAllLp : MemLp F 2 ((μ 0).prod ν) := by
        simpa only [packetMeasure, ν] using
          packet_memLp (n + 1) μ hF ⟨hhead, htailOsc⟩
      have hmeanStrong :
          StronglyMeasurable (fun b => ∫ rest, F (b, rest) ∂ν) :=
        hF.integral_prod_right'
      let x₀ : PacketSpace B (n + 1) := Classical.choice inferInstance
      let C : ℝ := |F x₀| + ∑ i, |a i|
      have hmeanBound (b : B) :
          ‖∫ rest, F (b, rest) ∂ν‖ ≤ C := by
        calc
          ‖∫ rest, F (b, rest) ∂ν‖ ≤
              ∫ rest, ‖F (b, rest)‖ ∂ν :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _ : PacketSpace B n, C ∂ν := by
            refine integral_mono ((hsectionLp b).integrable one_le_two).norm
              (integrable_const _) ?_
            intro rest
            exact packet_norm_bound (n + 1)
              ⟨hhead, htailOsc⟩ x₀ (b, rest)
          _ = C := by simp
      have hmeanLp :
          MemLp (fun b => ∫ rest, F (b, rest) ∂ν) 2 (μ 0) := by
        apply MemLp.of_bound hmeanStrong.aestronglyMeasurable C
        filter_upwards with b
        exact hmeanBound b
      have hdecomp := variance_prod_decomposition (μ 0) ν
        hAllLp hsectionLp hmeanLp
      change Var[F; (μ 0).prod ν] ≤ (∑ i, a i ^ 2) / 2
      have htailBound (b : B) :
          Var[fun rest => F (b, rest); ν] ≤
            (∑ i : Fin (n + 1), a i.succ ^ 2) / 2 := by
        dsimp only [ν]
        exact ih (fun i => μ i.succ) (hsectionStrong b)
          (fun i => ha i.succ) (htailOsc b)
      have hvarIntegrable :
          Integrable (fun b =>
            Var[fun rest => F (b, rest); ν]) (μ 0) := by
        simp_rw [variance_eq_sub (hsectionLp _)]
        exact hAllLp.integrable_sq.integral_prod_left.sub hmeanLp.integrable_sq
      have hint :
          (∫ b, Var[fun rest => F (b, rest); ν] ∂μ 0) ≤
            (∑ i : Fin (n + 1), a i.succ ^ 2) / 2 := by
        calc
          (∫ b, Var[fun rest => F (b, rest); ν] ∂μ 0) ≤
              ∫ _ : B, (∑ i : Fin (n + 1), a i.succ ^ 2) / 2 ∂μ 0 := by
                exact integral_mono hvarIntegrable (integrable_const _) htailBound
          _ = (∑ i : Fin (n + 1), a i.succ ^ 2) / 2 := by simp
      have hmeanOsc (b b' : B) :
          |(∫ rest, F (b, rest) ∂ν) -
              ∫ rest, F (b', rest) ∂ν| ≤ a 0 := by
        exact integral_abs_sub_le_of_pairwise ν
          ((hsectionLp b).integrable one_le_two)
          ((hsectionLp b').integrable one_le_two)
          (fun rest => hhead b b' rest)
      have hheadVar :
          Var[fun b => ∫ rest, F (b, rest) ∂ν; μ 0] ≤
            a 0 ^ 2 / 2 :=
        variance_le_half_sq_of_pairwise (μ 0) hmeanLp
          (ha 0) hmeanOsc
      calc
        Var[F; (μ 0).prod ν] =
            (∫ b, Var[fun rest => F (b, rest); ν] ∂μ 0) +
              Var[fun b => ∫ rest, F (b, rest) ∂ν; μ 0] := hdecomp
        _ ≤ (∑ i : Fin (n + 1), a i.succ ^ 2) / 2 +
              a 0 ^ 2 / 2 := add_le_add hint hheadVar
        _ = (∑ i, a i ^ 2) / 2 := by
          have hs :
              (∑ i, a i ^ 2) =
                a 0 ^ 2 + ∑ i : Fin (n + 1), a i.succ ^ 2 :=
            Fin.sum_univ_succ (fun i => a i ^ 2)
          rw [hs]
          ring

/-- Effective degree associated with indexed packet sizes.  Unlike a
`Finset` of sizes, the indexed definition retains multiplicities. -/
noncomputable def indexedPacketEffectiveDegree
    {q : ℕ} (d : ℝ) (packetSize : Fin q → ℝ) : ℝ :=
  d ^ 2 / ∑ i, packetSize i ^ 2

/-- The displayed packet-effective-degree form of the manuscript bound. -/
theorem packet_efron_stein_effective_degree
    {B : Type u} [MeasurableSpace B] [Nonempty B]
    (n : ℕ) (μ : Fin (n + 1) → Measure B)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)]
    {F : PacketSpace B n → ℝ}
    (packetSize : Fin (n + 1) → ℝ) (d L : ℝ)
    (hF : StronglyMeasurable F)
    (hsize : ∀ i, 0 ≤ packetSize i)
    (hL : 0 ≤ L) (hd : 0 < d)
    (hsizeSq : (∑ i, packetSize i ^ 2) ≠ 0)
    (hosc : HasPacketOscillation n F
      (fun i => packetSize i * L / d)) :
    Var[F; packetMeasure n μ] ≤
      L ^ 2 / (2 * indexedPacketEffectiveDegree d packetSize) := by
  have ha (i : Fin (n + 1)) :
      0 ≤ packetSize i * L / d := by
    exact div_nonneg (mul_nonneg (hsize i) hL) hd.le
  have hbase := packet_efron_stein n μ hF ha hosc
  calc
    Var[F; packetMeasure n μ] ≤
        (∑ i, (packetSize i * L / d) ^ 2) / 2 := hbase
    _ = ((L ^ 2 / d ^ 2) * ∑ i, packetSize i ^ 2) / 2 := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hd.ne']
    _ = L ^ 2 / (2 * indexedPacketEffectiveDegree d packetSize) := by
      unfold indexedPacketEffectiveDegree
      field_simp [hd.ne', hsizeSq]

end Renewal.PacketEfronStein
