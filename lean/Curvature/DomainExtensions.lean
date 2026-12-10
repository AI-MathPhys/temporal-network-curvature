import Mathlib

/-!
# Supplementary Part G: Domain Extensions & Information-Theoretic Identities

This module mechanically verifies the four auxiliary analytical derivations in
Supplementary Section `supp:nonident_compression` (Part G):

1. **Compensated shared-wave multi-pool model (`supp:G1`, `eq:supp_multipool_deriv`)**:
   Exact derivative `∂P_{≥2}(T; λ_c)/∂λ_c |_{λ_c=0}` and proof that for `m ≥ 3` pools with
   hit probabilities `p_i ∈ (0, 1)`, the derivative is strictly positive for small `T > 0`
   and strictly negative for large `T`, guaranteeing a finite-horizon sign reversal.
2. **Non-identifiability counterexamples (`supp:G3`)**:
   - Exact embedded XOR Markov-chain flip probability `q = (1/2)(1 - ∑_{g≥1} 2^{-g}(1 - 2ε)^g) = 2ε / (1 + 2ε)`.
   - Exact zero-pair-correlation collective-tail mixture: for `m ≥ 8`,
     `(1/m) + (1 - 1/m) * (-1/(m - 1)) = 0` while the all-negative tail amplification is `2^{m-1} / m > 1`.
3. **Decision-dependent Bayes value & Reid–Williamson entropy identity (`supp:G4`)**:
   Concavity of Bayes loss `g_t(u) = min(t(1-u), (1-t)u)`, nonnegativity of value of
   information `V(t) ≥ 0`, and the exact integral representation
   `∫_{0}^{1} g_t(u) / (t(1 - t)) dt = -(u ln u + (1 - u) ln(1 - u))` for `u ∈ (0, 1)`.
4. **Bernstein ellipse exponential bound (`supp:G5`)**:
   For `ρ = 1 + 2 / (s_max * W + 1)` with `s_max ≥ 0, W > 0`, the leftmost real part
   excursion `s_max * (ρ - 1)^2 / (4 * ρ)` satisfies `W * s_max * (ρ - 1)^2 / (4 * ρ) ≤ 1`,
   bounding `exp(u * s_max * (ρ - 1)^2 / (4 * ρ)) ≤ exp 1` on `u ∈ [0, W]`.
-/

namespace Curvature

open scoped BigOperators
open Finset

/-! ### Part G.1: Compensated Shared-Wave Multi-Pool Dislocation Model (`supp:G1`) -/

section SharedWave

/-- Subset escape probability `E_S(T; λ_c)` under marginal rate `λ` and shared-wave rate `λ_c`. -/
noncomputable def multipoolEscape {m : ℕ} (p : Fin m → ℝ) (lam T lam_c : ℝ)
    (S : Finset (Fin m)) : ℝ :=
  Real.exp (-T * ((S.card : ℝ) * lam - lam_c * (∑ i ∈ S, p i) +
    lam_c * (1 - ∏ i ∈ S, (1 - p i))))

/-- Probability `P_{≥2}(T; λ_c)` that at least two distinct pools are hit by horizon `T`. -/
noncomputable def multipoolProbGe2 {m : ℕ} (p : Fin m → ℝ) (lam T lam_c : ℝ) : ℝ :=
  1 + ((m : ℝ) - 1) * multipoolEscape p lam T lam_c Finset.univ -
    ∑ k : Fin m, multipoolEscape p lam T lam_c (Finset.univ.erase k)

/-- Excess-hit expectation `E[(X_S - 1)_+] = ∑_{i ∈ S} p_i - 1 + ∏_{i ∈ S} (1 - p_i)`. -/
def subsetExcessHit {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, p i) - 1 + ∏ i ∈ S, (1 - p i)

/-- Strict positivity of `subsetExcessHit` whenever `S` has at least two elements with `p_i ∈ (0, 1)`. -/
lemma subsetExcessHit_pos {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {S : Finset (Fin m)} (hcard : 2 ≤ S.card) :
    0 < subsetExcessHit p S := by
  unfold subsetExcessHit
  -- By induction on S: for |S| = 2, (p_a + p_b - 1) + (1 - p_a)(1 - p_b) = p_a p_b > 0;
  -- adding an element c with p_c ∈ (0, 1) strictly increases the expression.
  induction S using Finset.induction_on with
  | empty => simp at hcard
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hpa0 : 0 < p a := hp0 a
    have hpa1 : p a < 1 := hp1 a
    have hcard_s : 1 ≤ s.card := by
      have := Finset.card_insert_of_notMem ha
      omega
    by_cases h2 : 2 ≤ s.card
    · have ih_pos := ih h2
      have hprod_lt1 : ∏ i ∈ s, (1 - p i) < 1 := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have hsub : ∏ i ∈ s, (1 - p i) = (1 - p b) * ∏ i ∈ s.erase b, (1 - p i) :=
          (Finset.mul_prod_erase s (fun i => 1 - p i) hb).symm
        rw [hsub]
        have hrem_le1 : ∏ i ∈ s.erase b, (1 - p i) ≤ 1 :=
          Finset.prod_le_one (fun i _ => by linarith [hp1 i]) (fun i _ => by linarith [hp0 i])
        have hrem_nonneg : 0 ≤ ∏ i ∈ s.erase b, (1 - p i) :=
          Finset.prod_nonneg fun i _ => by linarith [hp1 i]
        nlinarith [hp0 b, hp1 b]
      nlinarith
    · have hs1 : s.card = 1 := by omega
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs1
      simp only [Finset.sum_singleton, Finset.prod_singleton]
      nlinarith [hp0 b, hp1 b]

/-- Exact derivative of `multipoolEscape` at `λ_c = 0`. -/
lemma hasDerivAt_multipoolEscape_zero {m : ℕ} (p : Fin m → ℝ) (lam T : ℝ)
    (S : Finset (Fin m)) :
    HasDerivAt (fun lam_c => multipoolEscape p lam T lam_c S)
      (T * Real.exp (-T * (S.card : ℝ) * lam) * subsetExcessHit p S) 0 := by
  unfold multipoolEscape subsetExcessHit
  have hlin : HasDerivAt
      (fun lam_c : ℝ => -T * ((S.card : ℝ) * lam - lam_c * (∑ i ∈ S, p i) +
        lam_c * (1 - ∏ i ∈ S, (1 - p i))))
      (T * ((∑ i ∈ S, p i) - 1 + ∏ i ∈ S, (1 - p i))) 0 := by
    have h1 : HasDerivAt (fun lam_c : ℝ => -T * ((S.card : ℝ) * lam) +
        (T * ((∑ i ∈ S, p i) - 1 + ∏ i ∈ S, (1 - p i))) * lam_c)
        (0 + (T * ((∑ i ∈ S, p i) - 1 + ∏ i ∈ S, (1 - p i))) * 1) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul _)
    have heq : (fun lam_c : ℝ => -T * ((S.card : ℝ) * lam - lam_c * (∑ i ∈ S, p i) +
          lam_c * (1 - ∏ i ∈ S, (1 - p i)))) =
        (fun lam_c : ℝ => -T * ((S.card : ℝ) * lam) +
          (T * ((∑ i ∈ S, p i) - 1 + ∏ i ∈ S, (1 - p i))) * lam_c) := by
      ext lam_c; ring
    rw [heq]
    simpa using h1
  have hexp := hlin.exp
  have hval : -T * ((S.card : ℝ) * lam - (0 : ℝ) * (∑ i ∈ S, p i) +
      (0 : ℝ) * (1 - ∏ i ∈ S, (1 - p i))) = -T * (S.card : ℝ) * lam := by ring
  rw [hval] at hexp
  convert hexp using 1
  ring

/-- **Exact first-order shared-wave derivative (`eq:supp_multipool_deriv`)**:
`∂P_{≥2}(T; λ_c)/∂λ_c |_{λ_c=0} = T e^{-mλT} [(m-1) E[(X-1)_+] - e^{λT} ∑_k E[(X_{-k}-1)_+]]`. -/
theorem multipool_shared_wave_deriv_zero {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → ℝ) (lam T : ℝ) :
    HasDerivAt (fun lam_c => multipoolProbGe2 p lam T lam_c)
      (T * Real.exp (-(m : ℝ) * lam * T) *
        (((m : ℝ) - 1) * subsetExcessHit p Finset.univ -
          Real.exp (lam * T) * ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k))) 0 := by
  unfold multipoolProbGe2
  have hV := hasDerivAt_multipoolEscape_zero p lam T Finset.univ
  have hsum : HasDerivAt
      (fun lam_c => ∑ k : Fin m, multipoolEscape p lam T lam_c (Finset.univ.erase k))
      (∑ k : Fin m, T * Real.exp (-T * ((Finset.univ.erase k).card : ℝ) * lam) *
        subsetExcessHit p (Finset.univ.erase k)) 0 :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_multipoolEscape_zero p lam T (Finset.univ.erase k)
  have hcomb := ((hasDerivAt_const 0 (1 : ℝ)).add (hV.const_mul ((m : ℝ) - 1))).sub hsum
  convert hcomb using 1
  have hcardV : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
  have hcardE : ∀ k : Fin m, ((Finset.univ.erase k).card : ℝ) = (m : ℝ) - 1 := by
    intro k
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.cast_sub hm, Nat.cast_one]
  have hexpE : ∀ k : Fin m,
      Real.exp (-T * ((Finset.univ.erase k).card : ℝ) * lam) =
        Real.exp (-(m : ℝ) * lam * T) * Real.exp (lam * T) := by
    intro k
    rw [hcardE k, ← Real.exp_add]
    congr 1; ring
  rw [hcardV]
  have hsum_rw :
      ∑ k : Fin m, T * Real.exp (-T * ((Finset.univ.erase k).card : ℝ) * lam) *
          subsetExcessHit p (Finset.univ.erase k) =
        T * Real.exp (-(m : ℝ) * lam * T) * Real.exp (lam * T) *
          ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hexpE k]; ring
  rw [hsum_rw]
  have hexpV : Real.exp (-T * (m : ℝ) * lam) = Real.exp (-(m : ℝ) * lam * T) := by
    congr 1; ring
  rw [hexpV]
  ring

/-- **Algebraic identity**: `(m - 1) E[(X-1)_+] - ∑_k E[(X_{-k}-1)_+] = P(∑ B_i ≥ 2) > 0`
Wait: actually `(m-1)(∑p_i - 1 + Q) - ∑_k(∑_{i≠k}p_i - 1 + Q_{-k}) = 1 - Q - ∑_k p_k Q_{-k} = P(∑B_i ≥ 2)`! -/
lemma multipool_small_T_bracket {m : ℕ} (p : Fin m → ℝ) :
    ((m : ℝ) - 1) * subsetExcessHit p Finset.univ -
      ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k) =
    1 - ∏ i : Fin m, (1 - p i) - ∑ k : Fin m, p k * ∏ i ∈ Finset.univ.erase k, (1 - p i) := by
  unfold subsetExcessHit
  have hsum_er : ∑ k : Fin m, ∑ i ∈ Finset.univ.erase k, p i = ((m : ℝ) - 1) * ∑ i : Fin m, p i := by
    have hpt : ∀ k : Fin m, ∑ i ∈ Finset.univ.erase k, p i = (∑ i : Fin m, p i) - p k := by
      intro k
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
      linarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hprod_split : ∀ k : Fin m,
      ∏ i ∈ Finset.univ.erase k, (1 - p i) =
        (∏ i : Fin m, (1 - p i)) + p k * ∏ i ∈ Finset.univ.erase k, (1 - p i) := by
    intro k
    have h := (Finset.mul_prod_erase Finset.univ (fun i => 1 - p i) (Finset.mem_univ k)).symm
    linarith
  have hsum_prod :
      ∑ k : Fin m, ∏ i ∈ Finset.univ.erase k, (1 - p i) =
        (m : ℝ) * (∏ i : Fin m, (1 - p i)) +
          ∑ k : Fin m, p k * ∏ i ∈ Finset.univ.erase k, (1 - p i) := by
    rw [Finset.sum_congr rfl fun k _ => hprod_split k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sub :
      ∑ k : Fin m, ((∑ i ∈ Finset.univ.erase k, p i) - 1 + ∏ i ∈ Finset.univ.erase k, (1 - p i)) =
        (∑ k : Fin m, ∑ i ∈ Finset.univ.erase k, p i) - (m : ℝ) +
          ∑ k : Fin m, ∏ i ∈ Finset.univ.erase k, (1 - p i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_sub, hsum_er, hsum_prod]
  ring

/-- `1 - ∏ (1 - p_i) - ∑_k p_k ∏_{i ≠ k} (1 - p_i) > 0` for `m ≥ 2` and `p_i ∈ (0, 1)`. -/
lemma prob_at_least_two_hits_pos {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    0 < 1 - ∏ i : Fin m, (1 - p i) - ∑ k : Fin m, p k * ∏ i ∈ Finset.univ.erase k, (1 - p i) := by
  -- Use induction over subsets S of Fin m!
  have hgen : ∀ S : Finset (Fin m), 2 ≤ S.card →
      0 < 1 - ∏ i ∈ S, (1 - p i) - ∑ k ∈ S, p k * ∏ i ∈ S.erase k, (1 - p i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; simp at h
    | @insert a s ha ih =>
      intro hcard
      have hpa0 : 0 < p a := hp0 a
      have hpa1 : p a < 1 := hp1 a
      have h1 : ∏ i ∈ insert a s, (1 - p i) = (1 - p a) * ∏ i ∈ s, (1 - p i) :=
        Finset.prod_insert ha
      have h2 : ∑ k ∈ insert a s, p k * ∏ i ∈ (insert a s).erase k, (1 - p i) =
          p a * (∏ i ∈ s, (1 - p i)) +
            (1 - p a) * ∑ k ∈ s, p k * ∏ i ∈ s.erase k, (1 - p i) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        have her : (insert a s).erase k = insert a (s.erase k) := Finset.erase_insert_of_ne hka.symm
        rw [her, Finset.prod_insert (fun hm' => ha (Finset.mem_of_mem_erase hm'))]
        ring
      rw [h1, h2]
      have hrem : 1 - (1 - p a) * ∏ i ∈ s, (1 - p i) -
            (p a * ∏ i ∈ s, (1 - p i) + (1 - p a) * ∑ k ∈ s, p k * ∏ i ∈ s.erase k, (1 - p i)) =
          p a * (1 - ∏ i ∈ s, (1 - p i)) +
            (1 - p a) * (1 - ∏ i ∈ s, (1 - p i) - ∑ k ∈ s, p k * ∏ i ∈ s.erase k, (1 - p i)) := by
        ring
      rw [hrem]
      have hprod_lt1 : ∏ i ∈ s, (1 - p i) < 1 := by
        have hs_pos : 0 < s.card := by
          have := Finset.card_insert_of_notMem ha; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hs_pos
        rw [(Finset.mul_prod_erase s (fun i => 1 - p i) hb).symm]
        have hle1 : ∏ i ∈ s.erase b, (1 - p i) ≤ 1 :=
          Finset.prod_le_one (fun i _ => by linarith [hp1 i]) (fun i _ => by linarith [hp0 i])
        have hnn : 0 ≤ ∏ i ∈ s.erase b, (1 - p i) :=
          Finset.prod_nonneg fun i _ => by linarith [hp1 i]
        nlinarith [hp0 b, hp1 b]
      by_cases hs2 : 2 ≤ s.card
      · have ih_pos := ih hs2
        nlinarith
      · have hs1 : s.card = 1 := by
          have := Finset.card_insert_of_notMem ha; omega
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs1
        simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
          Finset.prod_empty, mul_one]
        nlinarith [hp0 b, hp1 b]
  exact hgen Finset.univ (by simpa using hm)

/-- **Finite-horizon sign reversal of shared dislocation waves (`supp:G1`)**:
For `m ≥ 3` pools with `λ > 0` and `p_i ∈ (0, 1)`, the derivative `∂P_{≥2}(T; 0)/∂λ_c` is
strictly positive for sufficiently small `T > 0` and strictly negative for sufficiently large `T`. -/
theorem multipool_shared_wave_sign_reversal {m : ℕ} (hm : 3 ≤ m)
    {p : Fin m → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    (∃ T_small > 0, 0 < T_small * Real.exp (-(m : ℝ) * lam * T_small) *
      (((m : ℝ) - 1) * subsetExcessHit p Finset.univ -
        Real.exp (lam * T_small) * ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k))) ∧
    (∃ T_large > 0, T_large * Real.exp (-(m : ℝ) * lam * T_large) *
      (((m : ℝ) - 1) * subsetExcessHit p Finset.univ -
        Real.exp (lam * T_large) * ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k)) < 0) := by
  set A := ((m : ℝ) - 1) * subsetExcessHit p Finset.univ
  set B := ∑ k : Fin m, subsetExcessHit p (Finset.univ.erase k)
  have hB_pos : 0 < B := by
    apply Finset.sum_pos
    · intro k _
      apply subsetExcessHit_pos hp0 hp1
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      omega
    · have : 0 < m := by omega
      exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
  have hAB : 0 < A - B := by
    have hbr := multipool_small_T_bracket p
    have hpos := prob_at_least_two_hits_pos (by omega) hp0 hp1
    linarith
  constructor
  · -- Choose T_small > 0 so that exp(lam * T_small) < A / B
    have hratio : 1 < A / B := by
      rw [one_lt_div hB_pos]; linarith
    set T_small := Real.log (A / B) / (2 * lam)
    have hlog_pos : 0 < Real.log (A / B) := Real.log_pos hratio
    have hTpos : 0 < T_small := div_pos hlog_pos (by positivity)
    refine ⟨T_small, hTpos, ?_⟩
    have hexp_lt : Real.exp (lam * T_small) < A / B := by
      have harg : lam * T_small < Real.log (A / B) := by
        have hEq : lam * T_small = Real.log (A / B) / 2 := by
          dsimp only [T_small]; field_simp
        linarith
      calc
        Real.exp (lam * T_small) < Real.exp (Real.log (A / B)) := Real.exp_lt_exp.mpr harg
        _ = A / B := Real.exp_log (by linarith)
    have hbr_pos : 0 < A - Real.exp (lam * T_small) * B := by
      have hmul := (lt_div_iff₀ hB_pos).mp hexp_lt
      linarith
    exact mul_pos (mul_pos hTpos (Real.exp_pos _)) hbr_pos
  · -- Choose T_large > 0 so that exp(lam * T_large) > A / B
    have hratio : 1 < A / B := by
      rw [one_lt_div hB_pos]; linarith
    set T_large := (Real.log (A / B) + 1) / lam
    have hlog_pos : 0 < Real.log (A / B) := Real.log_pos hratio
    have hTpos : 0 < T_large := div_pos (by linarith) hlam
    refine ⟨T_large, hTpos, ?_⟩
    have hexp_gt : A / B < Real.exp (lam * T_large) := by
      have harg : Real.log (A / B) < lam * T_large := by
        have hEq : lam * T_large = Real.log (A / B) + 1 := by
          dsimp only [T_large]; field_simp
        linarith
      calc
        A / B = Real.exp (Real.log (A / B)) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (lam * T_large) := Real.exp_lt_exp.mpr harg
    have hbr_neg : A - Real.exp (lam * T_large) * B < 0 := by
      have hmul := (div_lt_iff₀ hB_pos).mp hexp_gt
      linarith
    exact mul_neg_of_pos_of_neg (mul_pos hTpos (Real.exp_pos _)) hbr_neg

end SharedWave

/-! ### Part G.3: Non-Identifiability Counterexamples (`supp:G3`) -/

section NonIdentifiability

/-- **Embedded XOR Markov-chain flip formula (`supp:G3`)**:
For `G ~ Geometric(1/2)` on `{1, 2, ...}` (`P(G = g) = 2^{-g}`) and flip parameter `ε ∈ (0, 1/2]`,
`q = (1/2) * (1 - ∑'_{g : ℕ} (1/2)^(g+1) * (1 - 2ε)^(g+1)) = 2ε / (1 + 2ε)`. -/
theorem xor_markov_flip_probability {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) * (1 - ∑' g : ℕ, ((1 / 2 : ℝ) * (1 - 2 * ε)) ^ (g + 1)) =
      (2 * ε) / (1 + 2 * ε) := by
  set r : ℝ := (1 / 2 : ℝ) * (1 - 2 * ε)
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; nlinarith
  have hr_lt1 : r < 1 := by dsimp only [r]; nlinarith
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nonneg]; exact hr_lt1
  have hsum : (∑' g : ℕ, r ^ (g + 1)) = r / (1 - r) := by
    have h1 : (fun g : ℕ => r ^ (g + 1)) = fun g : ℕ => r * r ^ g := by
      ext g; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hr_norm]
    ring
  rw [hsum]
  have h12e : 1 + 2 * ε ≠ 0 := by linarith
  have hden : 1 - r = (1 + 2 * ε) / 2 := by dsimp only [r]; ring
  rw [hden]
  dsimp only [r]
  field_simp [h12e]
  ring

/-- **Zero-pair-correlation collective-tail mixture (`supp:G3`)**:
For `m ≥ 8`, the symmetric mixture with mass `1/m` on `±1` and `1 - 1/m` on balanced sign
vectors has exact pair correlation `0` while amplifying the all-negative tail probability
from `2^{-m}` to `1/(2m)` by the factor `2^{m-1} / m > 1`. -/
theorem zero_pair_correlation_collective_tail {m : ℕ} (hm : 8 ≤ m) :
    (1 / (m : ℝ) + (1 - 1 / (m : ℝ)) * (-1 / ((m : ℝ) - 1)) = 0) ∧
    ((1 / (2 * (m : ℝ))) / ((2 : ℝ)⁻¹ ^ m) = (2 : ℝ) ^ (m - 1) / (m : ℝ)) ∧
    (1 < (2 : ℝ) ^ (m - 1) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hm_ne, hm1_ne]; ring
  · have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    rw [inv_pow, div_inv_eq_mul, hpow]
    field_simp [hm_ne]
  · rw [one_lt_div hm_pos]
    -- Show m < 2^(m-1) for all m ≥ 8 by induction
    have hnat : ∀ n : ℕ, 4 ≤ n → n < 2 ^ (n - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, pow_succ]
        omega
    exact_mod_cast hnat m (by omega)

end NonIdentifiability

/-! ### Part G.4: Bayes Decision Value & Reid–Williamson Entropy Identity (`supp:G4`) -/

section BayesValue

/-- Cost-weighted Bayes risk `g_t(u) = min(t (1 - u), (1 - t) u)` at threshold `t ∈ (0, 1)`. -/
def bayesLoss (t u : ℝ) : ℝ :=
  min (t * (1 - u)) ((1 - t) * u)

/-- `g_t` is concave on `ℝ`: for `α, β ≥ 0` with `α + β = 1`,
`α g_t(u) + β g_t(v) ≤ g_t(α u + β v)`. -/
theorem bayesLoss_concave (t : ℝ) : ConcaveOn ℝ Set.univ (bayesLoss t) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ α β hα hβ hab
  unfold bayesLoss
  simp only [smul_eq_mul]
  apply le_min
  · have hu : min (t * (1 - u)) ((1 - t) * u) ≤ t * (1 - u) := min_le_left _ _
    have hv : min (t * (1 - v)) ((1 - t) * v) ≤ t * (1 - v) := min_le_left _ _
    have hlin : α * (t * (1 - u)) + β * (t * (1 - v)) = t * (1 - (α * u + β * v)) := by
      have : 1 - (α * u + β * v) = α * (1 - u) + β * (1 - v) := by
        calc 1 - (α * u + β * v) = (α + β) - (α * u + β * v) := by rw [hab]
          _ = α * (1 - u) + β * (1 - v) := by ring
      rw [this]; ring
    nlinarith
  · have hu : min (t * (1 - u)) ((1 - t) * u) ≤ (1 - t) * u := min_le_right _ _
    have hv : min (t * (1 - v)) ((1 - t) * v) ≤ (1 - t) * v := min_le_right _ _
    have hlin : α * ((1 - t) * u) + β * ((1 - t) * v) = (1 - t) * (α * u + β * v) := by ring
    nlinarith

/-- Nonnegativity of finite-mixture Bayes value of additional history:
if `a = ∑_k w_k b_k` with `w_k ≥ 0, ∑_k w_k = 1`, then `V(t) = g_t(a) - ∑_k w_k g_t(b_k) ≥ 0`. -/
theorem bayesValue_nonneg {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (t : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) :
    0 ≤ bayesLoss t (∑ k ∈ s, w k * b k) - ∑ k ∈ s, w k * bayesLoss t (b k) := by
  have h := (bayesLoss_concave t).le_map_sum (p := b) hw hsum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  linarith

/-- **Exact Reid–Williamson integral representation of binary entropy (`supp:G4`)**:
For every `u ∈ (0, 1)`,
`∫ t in (0 : ℝ)..1, bayesLoss t u / (t * (1 - t)) = -(u * Real.log u + (1 - u) * Real.log (1 - u))`. -/
theorem binary_entropy_eq_integral_bayesLoss {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ t in (0 : ℝ)..1, bayesLoss t u / (t * (1 - t)) =
      -(u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  -- Split at t = u:
  -- On (0, u], t(1-u) ≤ (1-t)u, so g_t(u)/(t(1-t)) = (1 - u) / (1 - t), integral = -(1-u) ln(1-u).
  -- On [u, 1), (1-t)u ≤ t(1-u), so g_t(u)/(t(1-t)) = u / t, integral = -u ln u.
  have h_left_eq : ∀ t ∈ Set.uIoo (0 : ℝ) u,
      bayesLoss t u / (t * (1 - t)) = (1 - u) / (1 - t) := by
    intro t ht
    rw [Set.uIoo_of_le (le_of_lt hu0)] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hmin : bayesLoss t u = t * (1 - u) := by
      unfold bayesLoss
      exact min_eq_left (by nlinarith [ht.2])
    rw [hmin]
    field_simp [ne_of_gt ht0, ht1]
  have h_right_eq : ∀ t ∈ Set.uIoo u (1 : ℝ),
      bayesLoss t u / (t * (1 - t)) = u / t := by
    intro t ht
    rw [Set.uIoo_of_le (le_of_lt hu1)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hmin : bayesLoss t u = (1 - t) * u := by
      unfold bayesLoss
      exact min_eq_right (by nlinarith [ht.1])
    rw [hmin]
    field_simp [ht0, ht1]
  have hint_left_rhs :
      ∫ t in (0 : ℝ)..u, (1 - u) / (1 - t) = -((1 - u) * Real.log (1 - u)) := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun x => -((1 - u) * Real.log (1 - x))) ((1 - u) / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hu0)] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t).comp t hd1
      have hd3 := (hd2.const_mul (1 - u)).neg
      convert hd3 using 1
      field_simp [h1t]
    have hcont : ContinuousOn (fun t : ℝ => (1 - u) / (1 - t)) (Set.uIcc 0 u) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hu0)] at ht
      simp only [id_eq]; linarith [ht.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp [Real.log_one]
  have hint_right_rhs :
      ∫ t in u..(1 : ℝ), u / t = -(u * Real.log u) := by
    have hF : ∀ t ∈ Set.uIcc u (1 : ℝ),
        HasDerivAt (fun x => u * Real.log x) (u / t) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hu1)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hd := (Real.hasDerivAt_log ht0).const_mul u
      convert hd using 1
    have hcont : ContinuousOn (fun t : ℝ => u / t) (Set.uIcc u 1) := by
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hu1)] at ht
      simp only [id_eq]; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp [Real.log_one]
  have hcont_left_rhs : IntervalIntegrable (fun t : ℝ => (1 - u) / (1 - t)) MeasureTheory.volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hu0)] at ht
    simp only [id_eq]; linarith [ht.2]
  have hcont_right_rhs : IntervalIntegrable (fun t : ℝ => u / t) MeasureTheory.volume u 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hu1)] at ht
    simp only [id_eq]; linarith [ht.1]
  have h_left_ioc : ∀ t ∈ Set.uIoc (0 : ℝ) u,
      bayesLoss t u / (t * (1 - t)) = (1 - u) / (1 - t) := by
    intro t ht
    rw [Set.uIoc_of_le (le_of_lt hu0)] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hmin : bayesLoss t u = t * (1 - u) := by
      unfold bayesLoss
      exact min_eq_left (by nlinarith [ht.2])
    rw [hmin]
    field_simp [ne_of_gt ht0, ht1]
  have h_right_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc u (1 : ℝ) →
      bayesLoss t u / (t * (1 - t)) = u / t := by
    have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne1] with t htne ht
    rw [Set.uIoc_of_le (le_of_lt hu1)] at ht
    exact h_right_eq t (by rw [Set.uIoo_of_le (le_of_lt hu1)]; exact ⟨ht.1, lt_of_le_of_ne ht.2 htne⟩)
  have hint1 : IntervalIntegrable (fun t => bayesLoss t u / (t * (1 - t))) MeasureTheory.volume 0 u :=
    hcont_left_rhs.congr (fun t ht => (h_left_ioc t ht).symm)
  have hint2 : IntervalIntegrable (fun t => bayesLoss t u / (t * (1 - t))) MeasureTheory.volume u 1 :=
    hcont_right_rhs.congr_ae (by
      change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc u 1),
        u / t = bayesLoss t u / (t * (1 - t))
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [h_right_ae] with t ht hmem
      exact (ht hmem).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h_left_ioc),
      intervalIntegral.integral_congr_ae h_right_ae,
      hint_left_rhs, hint_right_rhs]
  ring

end BayesValue

/-! ### Part G.5: Bernstein Ellipse Leftmost-Real-Part Bound (`supp:G5`) -/

section BernsteinEllipse

/-- **Bernstein-ellipse Laplace excursion bound (`supp:G5`)**:
For `s_max ≥ 0`, `W > 0`, and Bernstein ellipse radius `ρ = 1 + 2 / (s_max * W + 1)`,
the maximum negative real excursion `s_max * (ρ - 1)^2 / (4 * ρ)` satisfies
`W * (s_max * (ρ - 1)^2 / (4 * ρ)) ≤ 1`. Consequently, for all `u ∈ [0, W]`,
`Real.exp (u * (s_max * (ρ - 1)^2 / (4 * ρ))) ≤ Real.exp 1`. -/
theorem bernstein_ellipse_excursion_le_one {s_max W : ℝ} (hs : 0 ≤ s_max) (hW : 0 < W) :
    let ρ := 1 + 2 / (s_max * W + 1)
    W * (s_max * (ρ - 1) ^ 2 / (4 * ρ)) ≤ 1 ∧
    ∀ u ∈ Set.Icc (0 : ℝ) W, Real.exp (u * (s_max * (ρ - 1) ^ 2 / (4 * ρ))) ≤ Real.exp 1 := by
  dsimp only
  set M := s_max * W + 1
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  set ρ := 1 + 2 / M
  have hρ_sub : ρ - 1 = 2 / M := by dsimp only [ρ]; ring
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hle : W * (s_max * (ρ - 1) ^ 2 / (4 * ρ)) ≤ 1 := by
    rw [hρ_sub]
    have hEq : W * (s_max * (2 / M) ^ 2 / (4 * ρ)) = (s_max * W) / (M ^ 2 * ρ) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hρ_pos]; ring
    rw [hEq, div_le_one (by positivity)]
    have hM2ρ : M ^ 2 * ρ = M ^ 2 + 2 * M := by
      dsimp only [ρ]; field_simp [ne_of_gt hM_pos]
    rw [hM2ρ]
    dsimp only [M]
    nlinarith
  refine ⟨hle, ?_⟩
  intro u hu
  apply Real.exp_le_exp.mpr
  have hfac_nonneg : 0 ≤ s_max * (ρ - 1) ^ 2 / (4 * ρ) := by positivity
  calc
    u * (s_max * (ρ - 1) ^ 2 / (4 * ρ)) ≤ W * (s_max * (ρ - 1) ^ 2 / (4 * ρ)) :=
      mul_le_mul_of_nonneg_right hu.2 hfac_nonneg
    _ ≤ 1 := hle

end BernsteinEllipse

end Curvature
