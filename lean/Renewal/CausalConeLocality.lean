import Renewal.CausalCone
import Renewal.StateDependentThinning

/-!
# Deterministic locality of the backward causal cone

The backward cone is useful only after proving that proposals outside it
cannot affect the observed block.  This file proves that locality theorem for
finite chronological reset proposals.  Two acceptance fields need agree only
on the labels retained by `CausalCone.marked`; outside labels may be thinned
differently.
-/

namespace Renewal.CausalCone

open Renewal.FinitePDMP

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Two age configurations agree on the specified finite vertex set. -/
def AgesAgreeOn (vertices : Finset V) (x y : V → ℝ) : Prop :=
  ∀ u ∈ vertices, x u = y u

omit [DecidableEq V] in
theorem AgesAgreeOn.mono
    {small large : Finset V} {x y : V → ℝ}
    (hagree : AgesAgreeOn large x y) (hsub : small ⊆ large) :
    AgesAgreeOn small x y :=
  fun u hu => hagree u (hsub hu)

theorem applySingleCandidateMark_preserves_agreement
    (vertices edge : Finset V) (accept : Bool) (x y : V → ℝ)
    (hagree : AgesAgreeOn vertices x y) :
    AgesAgreeOn vertices
      (applySingleCandidateMark edge x accept)
      (applySingleCandidateMark edge y accept) := by
  intro u hu
  cases accept with
  | false =>
      simpa [applySingleCandidateMark] using hagree u hu
  | true =>
      by_cases hue : u ∈ edge
      · simp [applySingleCandidateMark, resetEdge, hue]
      · simpa [applySingleCandidateMark, resetEdge, hue] using hagree u hu

theorem applySingleCandidateMark_agrees_of_disjoint
    (vertices edge : Finset V) (accept : Bool) (age : V → ℝ)
    (hdisjoint : Disjoint edge vertices) :
    AgesAgreeOn vertices
      (applySingleCandidateMark edge age accept) age := by
  intro u hu
  cases accept with
  | false => simp [applySingleCandidateMark]
  | true =>
      have hue : u ∉ edge := by
        intro hue
        exact Finset.disjoint_left.mp hdisjoint hue hu
      simp [applySingleCandidateMark, resetEdge, hue]

/-- Apply chronological accept/reject decisions to a finite proposal list. -/
def applyAcceptedProposalSchedule
    (proposals : List (I × Hyperedge V))
    (accept : I → Bool) : (V → ℝ) → (V → ℝ)
  | age =>
      proposals.foldl
        (fun current proposal =>
          applySingleCandidateMark proposal.2 current (accept proposal.1))
        age

omit [DecidableEq I] in
@[simp] theorem applyAcceptedProposalSchedule_nil
    (accept : I → Bool) (age : V → ℝ) :
    applyAcceptedProposalSchedule ([] : List (I × Hyperedge V))
      accept age = age := rfl

omit [DecidableEq I] in
@[simp] theorem applyAcceptedProposalSchedule_cons
    (proposal : I × Hyperedge V)
    (proposals : List (I × Hyperedge V))
    (accept : I → Bool) (age : V → ℝ) :
    applyAcceptedProposalSchedule (proposal :: proposals) accept age =
      applyAcceptedProposalSchedule proposals accept
        (applySingleCandidateMark proposal.2 age (accept proposal.1)) := by
  rfl

/-- Exact finite causal locality.  Agreement of the initial states on the
backward vertex cone and agreement of thinning decisions on the recorded
proposal labels imply agreement on the focal seed at the horizon. -/
theorem applyAcceptedProposalSchedule_agrees_on_seed
    (seed : Finset V) (proposals : List (I × Hyperedge V))
    (accept₁ accept₂ : I → Bool) (x y : V → ℝ)
    (hinitial : AgesAgreeOn (marked seed proposals).1 x y)
    (hmarks : ∀ label ∈ (marked seed proposals).2,
      accept₁ label = accept₂ label) :
    AgesAgreeOn seed
      (applyAcceptedProposalSchedule proposals accept₁ x)
      (applyAcceptedProposalSchedule proposals accept₂ y) := by
  induction proposals generalizing seed x y with
  | nil =>
      simpa [applyAcceptedProposalSchedule] using hinitial
  | cons proposal proposals ih =>
      let tailCone := marked seed proposals
      by_cases hintersects :
          (proposal.2 ∩ tailCone.1).Nonempty
      · have hfull :
            marked seed (proposal :: proposals) =
              (proposal.2 ∪ tailCone.1, insert proposal.1 tailCone.2) := by
          simp [marked_cons, markedBackwardStep, tailCone, hintersects]
        have hdecision :
            accept₁ proposal.1 = accept₂ proposal.1 := by
          apply hmarks
          rw [hfull]
          simp
        have htailInitial : AgesAgreeOn tailCone.1 x y := by
          apply hinitial.mono
          rw [hfull]
          exact Finset.subset_union_right
        have hafter :
            AgesAgreeOn tailCone.1
              (applySingleCandidateMark proposal.2 x (accept₁ proposal.1))
              (applySingleCandidateMark proposal.2 y (accept₂ proposal.1)) := by
          rw [hdecision]
          exact applySingleCandidateMark_preserves_agreement
            tailCone.1 proposal.2 (accept₂ proposal.1) x y htailInitial
        have htailMarks :
            ∀ label ∈ tailCone.2, accept₁ label = accept₂ label := by
          intro label hlabel
          apply hmarks label
          rw [hfull]
          simp [hlabel]
        simpa [applyAcceptedProposalSchedule, tailCone] using
          ih seed
            (applySingleCandidateMark proposal.2 x (accept₁ proposal.1))
            (applySingleCandidateMark proposal.2 y (accept₂ proposal.1))
            hafter htailMarks
      · have hfull :
            marked seed (proposal :: proposals) = tailCone := by
          simp [marked_cons, markedBackwardStep, tailCone, hintersects]
        have htailInitial : AgesAgreeOn tailCone.1 x y := by
          simpa [hfull] using hinitial
        have hdisjoint : Disjoint proposal.2 tailCone.1 := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.mp hintersects
        have hleft := applySingleCandidateMark_agrees_of_disjoint
          tailCone.1 proposal.2 (accept₁ proposal.1) x hdisjoint
        have hright := applySingleCandidateMark_agrees_of_disjoint
          tailCone.1 proposal.2 (accept₂ proposal.1) y hdisjoint
        have hafter :
            AgesAgreeOn tailCone.1
              (applySingleCandidateMark proposal.2 x (accept₁ proposal.1))
              (applySingleCandidateMark proposal.2 y (accept₂ proposal.1)) := by
          intro u hu
          exact (hleft u hu).trans
            ((htailInitial u hu).trans (hright u hu).symm)
        have htailMarks :
            ∀ label ∈ tailCone.2, accept₁ label = accept₂ label := by
          intro label hlabel
          apply hmarks label
          simpa [hfull] using hlabel
        simpa [applyAcceptedProposalSchedule, tailCone] using
          ih seed
            (applySingleCandidateMark proposal.2 x (accept₁ proposal.1))
            (applySingleCandidateMark proposal.2 y (accept₂ proposal.1))
            hafter htailMarks

/-- In particular, changing all thinning decisions outside the recorded
causal marks leaves the observed block unchanged exactly. -/
theorem applyAcceptedProposalSchedule_eq_on_seed_of_same_initial
    (seed : Finset V) (proposals : List (I × Hyperedge V))
    (accept₁ accept₂ : I → Bool) (age : V → ℝ)
    (hmarks : ∀ label ∈ (marked seed proposals).2,
      accept₁ label = accept₂ label) :
    AgesAgreeOn seed
      (applyAcceptedProposalSchedule proposals accept₁ age)
      (applyAcceptedProposalSchedule proposals accept₂ age) := by
  apply applyAcceptedProposalSchedule_agrees_on_seed
  · intro u hu
    rfl
  · exact hmarks

/-- Acceptance field obtained by discarding every proposal mark outside the
finite backward cone. -/
def coneRestrictedAcceptance
    (seed : Finset V) (proposals : List (I × Hyperedge V))
    (accept : I → Bool) : I → Bool :=
  fun label =>
    if label ∈ (marked seed proposals).2 then accept label else false

/-- The complete finite proposal schedule and its cone-restricted schedule
give exactly the same observed ages.  Thus a finite cone is not only a size
bound: it is a sufficient set of graphical random inputs. -/
theorem applyAcceptedProposalSchedule_eq_coneRestricted_on_seed
    (seed : Finset V) (proposals : List (I × Hyperedge V))
    (accept : I → Bool) (age : V → ℝ) :
    AgesAgreeOn seed
      (applyAcceptedProposalSchedule proposals accept age)
      (applyAcceptedProposalSchedule proposals
        (coneRestrictedAcceptance seed proposals accept) age) := by
  apply applyAcceptedProposalSchedule_eq_on_seed_of_same_initial
  intro label hlabel
  simp [coneRestrictedAcceptance, hlabel]

end Renewal.CausalCone
