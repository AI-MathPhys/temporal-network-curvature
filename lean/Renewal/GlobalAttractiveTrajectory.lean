import Renewal.GlobalAttractiveCandidate
import Renewal.FinitePDMPClock

/-!
# All-edge attractive candidate trajectory

The one-step all-edge coupling is iterated by Ionescu--Tulcea.  At every
candidate index, each coordinate marginal is exactly the corresponding
original bounded uniformized finite-PDMP trajectory marginal.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

section GenericHomogeneousRecursion

variable {S : Type*} [MeasurableSpace S]

theorem inhomogeneousTrajectoryMeasure_const
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) :
    inhomogeneousTrajectoryMeasure (fun _ => K)
        (fun _ => inferInstance) initial =
      homogeneousTrajectoryMeasure K initial := by
  rfl

/-- Exact fixed-index recursion for the homogeneous trajectory law. -/
theorem homogeneousTrajectoryMeasure_map_succ
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) (n : ℕ) :
    (homogeneousTrajectoryMeasure K initial).map
        (fun path : ℕ → S => path (n + 1)) =
      K ∘ₘ ((homogeneousTrajectoryMeasure K initial).map
        (fun path : ℕ → S => path n)) := by
  let Kseq : ℕ → Kernel S S := fun _ => K
  let hKseq : ∀ k, IsMarkovKernel (Kseq k) := fun _ => inferInstance
  have hrec :=
    inhomogeneousTrajectoryMeasure_map_succ Kseq hKseq initial n
  simpa [Kseq, hKseq, inhomogeneousTrajectoryMeasure_const] using hrec

end GenericHomogeneousRecursion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Homogeneous Ionescu--Tulcea law of the complete all-edge attractive
candidate chain. -/
noncomputable def boundedGlobalAttractiveTrajectoryMeasure
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    Measure (ℕ → OrderedPairState V) := by
  let K := boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel K :=
    boundedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  exact homogeneousTrajectoryMeasure K initial

theorem boundedGlobalAttractiveTrajectoryMeasure_isProbability
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    IsProbabilityMeasure
      (boundedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial) := by
  let K := boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel K :=
    boundedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  change IsProbabilityMeasure (homogeneousTrajectoryMeasure K initial)
  exact homogeneousTrajectoryMeasure_isProbability K initial

/-- Exact lower-coordinate trajectory marginal at every candidate index. -/
theorem boundedGlobalAttractiveTrajectory_map_lower_at
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((boundedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => path n)).map (fun state => state.1.1) =
      (boundedUniformizedCandidateTrajectoryMeasure H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.1).map
        (fun path => path n) := by
  let coupledK :=
    boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    boundedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let coupledμ := homogeneousTrajectoryMeasure coupledK initial
  let singleμ := homogeneousTrajectoryMeasure singleK initial.1.1
  change ((coupledμ.map (fun path => path n)).map
      (fun state => state.1.1)) = singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [homogeneousTrajectoryMeasure_map_zero,
        homogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac'
        (show Measurable
          (fun state : OrderedPairState V => state.1.1) from
            measurable_fst.comp measurable_subtype_coe)]
  | succ n ih =>
      rw [homogeneousTrajectoryMeasure_map_succ,
        homogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind coupledK).map
        (fun state => state.1.1)) =
          (singleμ.map (fun path => path n)).bind singleK
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            (fun state => state.1.1)).bind singleK :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) coupledK singleK
            (fun state => state.1.1)
            (measurable_fst.comp measurable_subtype_coe)
            (boundedGlobalAttractiveCandidateKernel_map_lower_eq_bounded
              H coefficient hazard M Λ hΛ hcoefficient hhazard
              hhazardMeasurable hanti hglobal)
        _ = _ := by rw [ih]

/-- Exact upper-coordinate trajectory marginal at every candidate index. -/
theorem boundedGlobalAttractiveTrajectory_map_upper_at
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((boundedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => path n)).map (fun state => state.1.2) =
      (boundedUniformizedCandidateTrajectoryMeasure H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.2).map
        (fun path => path n) := by
  let coupledK :=
    boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    boundedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let coupledμ := homogeneousTrajectoryMeasure coupledK initial
  let singleμ := homogeneousTrajectoryMeasure singleK initial.1.2
  change ((coupledμ.map (fun path => path n)).map
      (fun state => state.1.2)) = singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [homogeneousTrajectoryMeasure_map_zero,
        homogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac'
        (show Measurable
          (fun state : OrderedPairState V => state.1.2) from
            measurable_snd.comp measurable_subtype_coe)]
  | succ n ih =>
      rw [homogeneousTrajectoryMeasure_map_succ,
        homogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind coupledK).map
        (fun state => state.1.2)) =
          (singleμ.map (fun path => path n)).bind singleK
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            (fun state => state.1.2)).bind singleK :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) coupledK singleK
            (fun state => state.1.2)
            (measurable_snd.comp measurable_subtype_coe)
            (boundedGlobalAttractiveCandidateKernel_map_upper_eq_bounded
              H coefficient hazard M Λ hΛ hcoefficient hhazard
              hhazardMeasurable hanti hglobal)
        _ = _ := by rw [ih]

end

end Renewal.FinitePDMP
