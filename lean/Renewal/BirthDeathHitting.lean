import Renewal.BirthDeathPotential

/-!
# Finite birth--death hitting-time sums

The formulas below are the exact telescoping solutions of the finite backward
equations.  They do not invoke a large-deviation principle.
-/

open scoped BigOperators

namespace Renewal.BirthDeathHitting

noncomputable def prefixWeight (ω : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), ω l

noncomputable def upwardTerm
    (birth ω : ℕ → ℝ) (k : ℕ) : ℝ :=
  prefixWeight ω k / (birth k * ω k)

noncomputable def upwardHittingFormula
    (birth ω : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, upwardTerm birth ω k

@[simp] theorem upwardHittingFormula_diag (birth ω : ℕ → ℝ) (j : ℕ) :
    upwardHittingFormula birth ω j j = 0 := by
  simp [upwardHittingFormula]

theorem upwardHittingFormula_step (birth ω : ℕ → ℝ) {i j : ℕ}
    (hij : i < j) :
    upwardHittingFormula birth ω i j =
      upwardTerm birth ω i + upwardHittingFormula birth ω (i + 1) j := by
  unfold upwardHittingFormula
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hij, Finset.sum_insert]
  simp

theorem prefixWeight_succ (ω : ℕ → ℝ) (k : ℕ) :
    prefixWeight ω (k + 1) = prefixWeight ω k + ω (k + 1) := by
  unfold prefixWeight
  rw [Finset.sum_range_succ]

/-- The upward hitting-time sum satisfies the birth--death backward equation.
Consequently it is the unique candidate for the expected hitting time once
the standard finite-chain first-step equation is established. -/
theorem upward_formula_backward_equation
    (birth death ω : ℕ → ℝ) {k j : ℕ}
    (hk : 0 < k) (hkj : k < j)
    (hBirth : birth k ≠ 0) (hBirthPred : birth (k - 1) ≠ 0)
    (_hDeath : death k ≠ 0)
    (hωk : ω k ≠ 0) (hωpred : ω (k - 1) ≠ 0)
    (hDB : birth (k - 1) * ω (k - 1) = death k * ω k) :
    birth k * (upwardHittingFormula birth ω (k + 1) j -
        upwardHittingFormula birth ω k j) +
      death k * (upwardHittingFormula birth ω (k - 1) j -
        upwardHittingFormula birth ω k j) = -1 := by
  have hkpred : k - 1 < j := by omega
  have hkstep := upwardHittingFormula_step birth ω hkj
  have hpredstep := upwardHittingFormula_step birth ω hkpred
  have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')
  rw [hsucc] at hpredstep
  have hdiffUp : upwardHittingFormula birth ω (k + 1) j -
      upwardHittingFormula birth ω k j = -upwardTerm birth ω k := by
    rw [hkstep]
    ring
  have hdiffDown : upwardHittingFormula birth ω (k - 1) j -
      upwardHittingFormula birth ω k j = upwardTerm birth ω (k - 1) := by
    rw [hpredstep]
    ring
  have hprefix : prefixWeight ω k = prefixWeight ω (k - 1) + ω k := by
    nth_rewrite 1 [← hsucc]
    simpa [hsucc] using prefixWeight_succ ω (k - 1)
  have hBirthTerm : birth k * upwardTerm birth ω k = prefixWeight ω k / ω k := by
    unfold upwardTerm
    field_simp [hBirth, hωk]
  have hDeathTerm : death k * upwardTerm birth ω (k - 1) =
      prefixWeight ω (k - 1) / ω k := by
    unfold upwardTerm
    field_simp [hBirthPred, hωk, hωpred]
    calc
      death k * prefixWeight ω (k - 1) * ω k =
          prefixWeight ω (k - 1) * (death k * ω k) := by ring
      _ = prefixWeight ω (k - 1) *
          (birth (k - 1) * ω (k - 1)) := by rw [hDB]
      _ = prefixWeight ω (k - 1) * birth (k - 1) * ω (k - 1) := by ring
  rw [hdiffUp, hdiffDown]
  have hmulNeg : birth k * (-upwardTerm birth ω k) =
      -(birth k * upwardTerm birth ω k) := by ring
  rw [hmulNeg, hBirthTerm, hDeathTerm, hprefix]
  field_simp [hωk]
  ring

/-- Reflecting lower-boundary first-step equation for the upward formula. -/
theorem upward_formula_zero_boundary_equation
    (birth ω : ℕ → ℝ) {j : ℕ} (hj : 0 < j)
    (hBirth : birth 0 ≠ 0) (hω : ω 0 ≠ 0) :
    birth 0 * (upwardHittingFormula birth ω 1 j -
      upwardHittingFormula birth ω 0 j) = -1 := by
  have hstep := upwardHittingFormula_step birth ω hj
  have hterm : birth 0 * upwardTerm birth ω 0 = 1 := by
    unfold upwardTerm prefixWeight
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    field_simp [hBirth, hω]
  rw [hstep]
  nlinarith

noncomputable def tailWeight (ω : ℕ → ℝ) (d k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc k d, ω l

noncomputable def downwardTerm
    (death ω : ℕ → ℝ) (d k : ℕ) : ℝ :=
  tailWeight ω d k / (death k * ω k)

noncomputable def downwardHittingFormula
    (death ω : ℕ → ℝ) (d i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc j i, downwardTerm death ω d k

@[simp] theorem downwardHittingFormula_diag
    (death ω : ℕ → ℝ) (d j : ℕ) :
    downwardHittingFormula death ω d j j = 0 := by
  simp [downwardHittingFormula]

theorem downwardHittingFormula_step (death ω : ℕ → ℝ) (d j : ℕ) {i : ℕ}
    (hji : j < i) :
    downwardHittingFormula death ω d i j =
      downwardHittingFormula death ω d (i - 1) j + downwardTerm death ω d i := by
  unfold downwardHittingFormula
  rw [← Finset.insert_Ioc_sub_one_right_eq_Ioc hji, Finset.sum_insert]
  · simp [add_comm]
  · simp
    omega

theorem tailWeight_step (ω : ℕ → ℝ) (d : ℕ) {k : ℕ} (hkd : k < d) :
    tailWeight ω d k = ω k + tailWeight ω d (k + 1) := by
  unfold tailWeight
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hkd.le, Finset.sum_insert]
  simp

/-- The downward hitting-time sum satisfies the interior backward equation. -/
theorem downward_formula_backward_equation
    (birth death ω : ℕ → ℝ) {d j k : ℕ}
    (hjk : j < k) (hkd : k < d)
    (hDeath : death k ≠ 0) (hDeathSucc : death (k + 1) ≠ 0)
    (hωk : ω k ≠ 0) (hωsucc : ω (k + 1) ≠ 0)
    (hDB : birth k * ω k = death (k + 1) * ω (k + 1)) :
    birth k * (downwardHittingFormula death ω d (k + 1) j -
        downwardHittingFormula death ω d k j) +
      death k * (downwardHittingFormula death ω d (k - 1) j -
        downwardHittingFormula death ω d k j) = -1 := by
  have hk1 : j < k + 1 := by omega
  have hkpred : k - 1 < k := Nat.sub_lt (by omega) (by omega)
  have hstepUp := downwardHittingFormula_step death ω d j hk1
  have hstep := downwardHittingFormula_step death ω d j hjk
  have hkback : k + 1 - 1 = k := by omega
  rw [hkback] at hstepUp
  have hdiffUp : downwardHittingFormula death ω d (k + 1) j -
      downwardHittingFormula death ω d k j = downwardTerm death ω d (k + 1) := by
    rw [hstepUp]
    ring
  have hdiffDown : downwardHittingFormula death ω d (k - 1) j -
      downwardHittingFormula death ω d k j = -downwardTerm death ω d k := by
    rw [hstep]
    ring
  have htail := tailWeight_step ω d hkd
  have hBirthTerm : birth k * downwardTerm death ω d (k + 1) =
      tailWeight ω d (k + 1) / ω k := by
    unfold downwardTerm
    field_simp [hDeathSucc, hωk, hωsucc]
    calc
      birth k * tailWeight ω d (k + 1) * ω k =
          tailWeight ω d (k + 1) * (birth k * ω k) := by ring
      _ = tailWeight ω d (k + 1) *
          (death (k + 1) * ω (k + 1)) := by rw [hDB]
      _ = tailWeight ω d (k + 1) * death (k + 1) * ω (k + 1) := by ring
  have hDeathTerm : death k * downwardTerm death ω d k =
      tailWeight ω d k / ω k := by
    unfold downwardTerm
    field_simp [hDeath, hωk]
  rw [hdiffUp, hdiffDown]
  have hneg : death k * (-downwardTerm death ω d k) =
      -(death k * downwardTerm death ω d k) := by ring
  rw [hneg, hBirthTerm, hDeathTerm, htail]
  field_simp [hωk]
  ring

/-- Reflecting upper-boundary first-step equation for the downward formula. -/
theorem downward_formula_top_boundary_equation
    (death ω : ℕ → ℝ) {d j : ℕ} (hjd : j < d)
    (hDeath : death d ≠ 0) (hω : ω d ≠ 0) :
    death d * (downwardHittingFormula death ω d (d - 1) j -
      downwardHittingFormula death ω d d j) = -1 := by
  have hstep := downwardHittingFormula_step death ω d j hjd
  have hterm : death d * downwardTerm death ω d d = 1 := by
    unfold downwardTerm tailWeight
    simp only [Finset.Icc_self, Finset.sum_singleton]
    field_simp [hDeath, hω]
  rw [hstep]
  nlinarith

/-- Generator characterization of a finite upward mean hitting time.  For a
finite CTMC this is the first-step/Dynkin equation, including the reflecting
boundary at zero and absorption at `j`. -/
def IsUpwardMeanHittingTime (birth death : ℕ → ℝ) (j : ℕ) (u : ℕ → ℝ) : Prop :=
  u j = 0 ∧
    (0 < j → birth 0 * (u 1 - u 0) = -1) ∧
    ∀ k, 0 < k → k < j →
      birth k * (u (k + 1) - u k) + death k * (u (k - 1) - u k) = -1

/-- Generator characterization of a finite downward mean hitting time, with
absorption at `j` and reflection at the upper endpoint `d`. -/
def IsDownwardMeanHittingTime
    (birth death : ℕ → ℝ) (d j : ℕ) (u : ℕ → ℝ) : Prop :=
  u j = 0 ∧
    (j < d → death d * (u (d - 1) - u d) = -1) ∧
    ∀ k, j < k → k < d →
      birth k * (u (k + 1) - u k) + death k * (u (k - 1) - u k) = -1

theorem upward_formula_isMeanHittingTime
    (birth death ω : ℕ → ℝ) (j : ℕ)
    (hBirth : ∀ k, k < j → birth k ≠ 0)
    (hDeath : ∀ k, 0 < k → k < j → death k ≠ 0)
    (hω : ∀ k, k < j → ω k ≠ 0)
    (hDB : ∀ k, 0 < k → k < j →
      birth (k - 1) * ω (k - 1) = death k * ω k) :
    IsUpwardMeanHittingTime birth death j
      (fun i => upwardHittingFormula birth ω i j) := by
  refine ⟨upwardHittingFormula_diag birth ω j, ?_, ?_⟩
  · intro hj
    exact upward_formula_zero_boundary_equation birth ω hj
      (hBirth 0 hj) (hω 0 hj)
  · intro k hk hkj
    exact upward_formula_backward_equation birth death ω hk hkj
      (hBirth k hkj) (hBirth (k - 1) (by omega)) (hDeath k hk hkj)
      (hω k hkj) (hω (k - 1) (by omega)) (hDB k hk hkj)

theorem downward_formula_isMeanHittingTime
    (birth death ω : ℕ → ℝ) (d j : ℕ)
    (hDeath : ∀ k, j < k → k ≤ d → death k ≠ 0)
    (hω : ∀ k, j < k → k ≤ d → ω k ≠ 0)
    (hDB : ∀ k, j < k → k < d →
      birth k * ω k = death (k + 1) * ω (k + 1)) :
    IsDownwardMeanHittingTime birth death d j
      (fun i => downwardHittingFormula death ω d i j) := by
  refine ⟨downwardHittingFormula_diag death ω d j, ?_, ?_⟩
  · intro hjd
    exact downward_formula_top_boundary_equation death ω hjd
      (hDeath d hjd le_rfl) (hω d hjd le_rfl)
  · intro k hjk hkd
    exact downward_formula_backward_equation birth death ω hjk hkd
      (hDeath k hjk hkd.le) (hDeath (k + 1) (by omega) (by omega))
      (hω k hjk hkd.le) (hω (k + 1) (by omega) (by omega))
      (hDB k hjk hkd)

/-- Uniqueness of the finite upward first-step system. -/
theorem upward_meanHittingTime_unique
    (birth death : ℕ → ℝ) (j : ℕ) (u v : ℕ → ℝ)
    (hBirth : ∀ k, k < j → birth k ≠ 0)
    (hu : IsUpwardMeanHittingTime birth death j u)
    (hv : IsUpwardMeanHittingTime birth death j v) :
    ∀ i, i ≤ j → u i = v i := by
  have hdelta : ∀ i, i ≤ j → u i - v i = u 0 - v 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hij
        rcases i with _ | i
        · rfl
        rcases i with _ | i
        · have hj : 0 < j := by omega
          have hueq := hu.2.1 hj
          have hveq := hv.2.1 hj
          have hz : birth 0 * ((u 1 - v 1) - (u 0 - v 0)) = 0 := by
            nlinarith
          have hzero := (mul_eq_zero.mp hz).resolve_left (hBirth 0 hj)
          linarith
        · let k := i + 1
          have hkj : k < j := by omega
          have hkpos : 0 < k := by omega
          have hprev := ih k (by omega) (by omega)
          have hprevprev := ih (k - 1) (by omega) (by omega)
          have hueq := hu.2.2 k hkpos hkj
          have hveq := hv.2.2 k hkpos hkj
          have hnext : k + 1 = i + 2 := by omega
          have hsub :
              birth k * ((u (k + 1) - u k) - (v (k + 1) - v k)) +
                death k * ((u (k - 1) - u k) - (v (k - 1) - v k)) = 0 := by
            linear_combination hueq - hveq
          have huk : u k = v k + (u 0 - v 0) := by linarith
          have hukm : u (k - 1) = v (k - 1) + (u 0 - v 0) := by linarith
          have hz : birth k *
              ((u (k + 1) - v (k + 1)) - (u 0 - v 0)) = 0 := by
            rw [huk, hukm] at hsub
            ring_nf at hsub ⊢
            exact hsub
          have hzero := (mul_eq_zero.mp hz).resolve_left (hBirth k hkj)
          rw [hnext] at hzero
          linarith
  have hjdelta := hdelta j le_rfl
  rw [hu.1, hv.1] at hjdelta
  intro i hij
  have hi := hdelta i hij
  linarith

/-- Uniqueness of the finite downward first-step system. -/
theorem downward_meanHittingTime_unique
    (birth death : ℕ → ℝ) (d j : ℕ) (u v : ℕ → ℝ)
    (hDeath : ∀ k, j < k → k ≤ d → death k ≠ 0)
    (hu : IsDownwardMeanHittingTime birth death d j u)
    (hv : IsDownwardMeanHittingTime birth death d j v) :
    ∀ i, j ≤ i → i ≤ d → u i = v i := by
  by_cases hjd : j < d
  · have hdelta : ∀ n, n ≤ d - j →
        u (d - n) - v (d - n) = u d - v d := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro hn
          rcases n with _ | n
          · simp
          rcases n with _ | n
          · have hueq := hu.2.1 hjd
            have hveq := hv.2.1 hjd
            have hz : death d *
                ((u (d - 1) - v (d - 1)) - (u d - v d)) = 0 := by
              nlinarith
            have hzero := (mul_eq_zero.mp hz).resolve_left (hDeath d hjd le_rfl)
            linarith
          · let k := d - (n + 1)
            have hjk : j < k := by omega
            have hkd : k < d := by omega
            have hk_le : k ≤ d := hkd.le
            have hnext := ih n (by omega) (by omega)
            have hhere := ih (n + 1) (by omega) (by omega)
            have hueq := hu.2.2 k hjk hkd
            have hveq := hv.2.2 k hjk hkd
            have hk_succ : k + 1 = d - n := by omega
            have hk_self : k = d - (n + 1) := rfl
            have hk_pred : k - 1 = d - (n + 2) := by omega
            rw [← hk_succ] at hnext
            rw [← hk_self] at hhere
            have hsub :
                birth k * ((u (k + 1) - u k) - (v (k + 1) - v k)) +
                  death k * ((u (k - 1) - u k) - (v (k - 1) - v k)) = 0 := by
              linear_combination hueq - hveq
            have hukp : u (k + 1) = v (k + 1) + (u d - v d) := by linarith
            have huk : u k = v k + (u d - v d) := by linarith
            have hz : death k *
                ((u (k - 1) - v (k - 1)) - (u d - v d)) = 0 := by
              rw [hukp, huk] at hsub
              ring_nf at hsub ⊢
              exact hsub
            have hzero := (mul_eq_zero.mp hz).resolve_left (hDeath k hjk hk_le)
            rw [hk_pred] at hzero
            have htarget : u (d - (n + 2)) - v (d - (n + 2)) = u d - v d := by
              linarith
            simpa [Nat.add_assoc] using htarget
    have hjdelta := hdelta (d - j) le_rfl
    have hdj : d - (d - j) = j := by omega
    rw [hdj, hu.1, hv.1] at hjdelta
    intro i hji hid
    have hdi : d - i ≤ d - j := Nat.sub_le_sub_left hji d
    have hi := hdelta (d - i) hdi
    have hddi : d - (d - i) = i := by omega
    rw [hddi] at hi
    linarith
  · intro i hji hid
    have hjeq : j = d := by omega
    have hieq : i = j := by omega
    rw [hieq, hu.1, hv.1]

/-- Exact finite upward and downward sums appearing in the manuscript. -/
theorem birth_death_hitting_time_formulas
    (birth death ω : ℕ → ℝ) (d i j : ℕ) :
    upwardHittingFormula birth ω i j =
        ∑ k ∈ Finset.Ico i j,
          (1 / (birth k * ω k)) * ∑ l ∈ Finset.range (k + 1), ω l ∧
      downwardHittingFormula death ω d i j =
        ∑ k ∈ Finset.Ioc j i,
          (1 / (death k * ω k)) * ∑ l ∈ Finset.Icc k d, ω l := by
  constructor
  · apply Finset.sum_congr rfl
    intro k _
    unfold upwardTerm prefixWeight
    ring
  · apply Finset.sum_congr rfl
    intro k _
    unfold downwardTerm tailWeight
    ring

end Renewal.BirthDeathHitting
