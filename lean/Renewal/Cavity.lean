import Renewal.Freezing

/-! # Exact cavity survival

This module isolates the measure-theoretic content of the cavity
Feynman--Kac formula.  A cavity path law is supplied as a measure on `Omega`;
the partner ages, including their marked post-event resets, are measurable
coordinates of that path.  The focal clock is then killed at the integrated
incident intensity.
-/

namespace Renewal

open MeasureTheory
open ProbabilityTheory
open scoped Interval

/-- The incident partner factor evaluated along a cavity path. -/
def cavityIncidentFactor {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (s : Real) : Real :=
  incidentFactor H C hazard (partnerAge omega s) i

/-- The killing rate of the focal age along a cavity path. -/
def cavityKillingRate {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (s : Real) : Real :=
  hazard i s * cavityIncidentFactor H C hazard partnerAge i omega s

/-- Integrated focal killing intensity through time `t`. -/
noncomputable def cumulativeCavityKilling {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (t : Real) : Real :=
  integral (μ := volume.restrict (Set.uIoc 0 t))
    (fun s => cavityKillingRate H C hazard partnerAge i omega s)

/-- Integrated target hazard through time `t`. -/
noncomputable def cumulativeTargetHazard {V : Type*}
    (hazard : V -> Real -> Real) (i : V) (t : Real) : Real :=
  integral (μ := volume.restrict (Set.uIoc 0 t)) (hazard i)

/-- Integrated fluctuation of the cavity factor around its balanced value one. -/
noncomputable def cumulativeCavityFluctuation {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (t : Real) : Real :=
  integral (μ := volume.restrict (Set.uIoc 0 t))
    (fun s => hazard i s *
      (cavityIncidentFactor H C hazard partnerAge i omega s - 1))

/-- Survival associated with the uncoupled target hazard. -/
noncomputable def targetHazardSurvival {V : Type*}
    (hazard : V -> Real -> Real) (i : V) (t : Real) : Real :=
  Real.exp (-cumulativeTargetHazard hazard i t)

/-- Survival obtained by first sampling a cavity path and then requiring an
independent unit exponential threshold to exceed its cumulative killing
intensity.  The integral is the mixture over the supplied cavity path law. -/
noncomputable def cavityClockSurvival
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega)
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real) : Real :=
  integral (μ := mu) (fun omega =>
    (expMeasure 1).real
      (Set.Ioi (cumulativeCavityKilling H C hazard partnerAge i omega t)))

/-- Event on the product of a cavity path space and an independent exponential
clock space that the focal clock has not fired through time `t`. -/
def cavityNoFocalEvent
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real) : Set (Omega × Real) :=
  {pair | cumulativeCavityKilling H C hazard partnerAge i pair.1 t < pair.2}

theorem measurableSet_cavityNoFocalEvent
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hMeasurable : Measurable
      (fun omega => cumulativeCavityKilling H C hazard partnerAge i omega t)) :
    MeasurableSet (cavityNoFocalEvent H C hazard partnerAge i t) :=
  measurableSet_lt (hMeasurable.comp measurable_fst) measurable_snd

/-- The product-measure probability of no focal firing is the
Feynman--Kac expectation.  Independence is represented by the product of the
cavity law and the unit exponential law. -/
theorem cavity_product_survival_eq_feynmanKac
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hMeasurable : Measurable
      (fun omega => cumulativeCavityKilling H C hazard partnerAge i omega t))
    (hKilling : forall omega,
      0 <= cumulativeCavityKilling H C hazard partnerAge i omega t) :
    (mu.prod (expMeasure 1)).real
        (cavityNoFocalEvent H C hazard partnerAge i t) =
      integral (μ := mu) (fun omega => Real.exp
        (-cumulativeCavityKilling H C hazard partnerAge i omega t)) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hEvent := measurableSet_cavityNoFocalEvent H C hazard partnerAge i t hMeasurable
  rw [Measure.real_def, Measure.prod_apply hEvent]
  rw [<- integral_toReal
    (measurable_measure_prodMk_left hEvent).aemeasurable
    (ae_of_all mu fun omega => (measure_ne_top (expMeasure 1) _).lt_top)]
  apply integral_congr_ae
  filter_upwards [] with omega
  simpa [cavityNoFocalEvent] using
    exponential_clock_no_event_probability
      (cumulativeCavityKilling H C hazard partnerAge i omega t) (hKilling omega)

/-- The averaged independent-clock construction is exactly the cavity
Feynman--Kac expectation. -/
theorem cavity_clock_survival_eq_feynmanKac
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega)
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hKilling : forall omega,
      0 <= cumulativeCavityKilling H C hazard partnerAge i omega t) :
    cavityClockSurvival mu H C hazard partnerAge i t =
      integral (μ := mu) (fun omega => Real.exp
        (-cumulativeCavityKilling H C hazard partnerAge i omega t)) := by
  apply integral_congr_ae
  filter_upwards [] with omega
  exact exponential_clock_no_event_probability _ (hKilling omega)

/-- The integrated cavity killing splits exactly into target and fluctuation
terms.  The hypotheses are precisely the two integrability conditions needed
to use linearity of the integral. -/
theorem cumulativeCavityKilling_eq_target_add_fluctuation
    {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (t : Real)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : Integrable
      (fun s => hazard i s *
        (cavityIncidentFactor H C hazard partnerAge i omega s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    cumulativeCavityKilling H C hazard partnerAge i omega t =
      cumulativeTargetHazard hazard i t +
        cumulativeCavityFluctuation H C hazard partnerAge i omega t := by
  rw [cumulativeCavityKilling, cumulativeTargetHazard,
    cumulativeCavityFluctuation, <- integral_add hTarget hFluctuation]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [cavityKillingRate]
  ring

/-- Pathwise exponential factorization underlying the cavity formula. -/
theorem cavity_killing_exponential_factorization
    {Omega V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (omega : Omega) (t : Real)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : Integrable
      (fun s => hazard i s *
        (cavityIncidentFactor H C hazard partnerAge i omega s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    Real.exp (-cumulativeCavityKilling H C hazard partnerAge i omega t) =
      targetHazardSurvival hazard i t *
        Real.exp (-cumulativeCavityFluctuation H C hazard partnerAge i omega t) := by
  rw [cumulativeCavityKilling_eq_target_add_fluctuation H C hazard partnerAge i omega t
    hTarget hFluctuation]
  simp only [targetHazardSurvival]
  rw [show -(cumulativeTargetHazard hazard i t +
      cumulativeCavityFluctuation H C hazard partnerAge i omega t) =
      -cumulativeTargetHazard hazard i t +
        -cumulativeCavityFluctuation H C hazard partnerAge i omega t by ring,
    Real.exp_add]

/-- Exact cavity Feynman--Kac factorization under a supplied cavity path law.
No independence or mean-field approximation is used. -/
theorem exact_cavity_survival_factorization
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega)
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : forall omega, Integrable
      (fun s => hazard i s *
        (cavityIncidentFactor H C hazard partnerAge i omega s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    integral (μ := mu)
        (fun omega => Real.exp
          (-cumulativeCavityKilling H C hazard partnerAge i omega t)) =
      targetHazardSurvival hazard i t *
        integral (μ := mu)
          (fun omega => Real.exp
            (-cumulativeCavityFluctuation H C hazard partnerAge i omega t)) := by
  rw [<- integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with omega
  exact cavity_killing_exponential_factorization H C hazard partnerAge i omega t
    hTarget (hFluctuation omega)

/-- Exact cavity survival identity in the independent exponential-clock
construction, including both equalities stated in the manuscript. -/
theorem exact_cavity_survival
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega)
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hKilling : forall omega,
      0 <= cumulativeCavityKilling H C hazard partnerAge i omega t)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : forall omega, Integrable
      (fun s => hazard i s *
        (cavityIncidentFactor H C hazard partnerAge i omega s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    cavityClockSurvival mu H C hazard partnerAge i t =
      integral (μ := mu) (fun omega => Real.exp
        (-cumulativeCavityKilling H C hazard partnerAge i omega t)) /\
    cavityClockSurvival mu H C hazard partnerAge i t =
      targetHazardSurvival hazard i t *
        integral (μ := mu) (fun omega => Real.exp
          (-cumulativeCavityFluctuation H C hazard partnerAge i omega t)) := by
  constructor
  · exact cavity_clock_survival_eq_feynmanKac mu H C hazard partnerAge i t hKilling
  · rw [cavity_clock_survival_eq_feynmanKac mu H C hazard partnerAge i t hKilling]
    exact exact_cavity_survival_factorization mu H C hazard partnerAge i t
      hTarget hFluctuation

/-- Product-space form of the exact cavity survival theorem.  This theorem
states the survival probability itself, rather than only its conditional
mixture representation. -/
theorem exact_cavity_survival_product
    {Omega V : Type*} [MeasurableSpace Omega] [DecidableEq V]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (H : Hypergraph V) (C : Hyperedge V -> Real)
    (hazard : V -> Real -> Real) (partnerAge : Omega -> Real -> V -> Real)
    (i : V) (t : Real)
    (hMeasurable : Measurable
      (fun omega => cumulativeCavityKilling H C hazard partnerAge i omega t))
    (hKilling : forall omega,
      0 <= cumulativeCavityKilling H C hazard partnerAge i omega t)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : forall omega, Integrable
      (fun s => hazard i s *
        (cavityIncidentFactor H C hazard partnerAge i omega s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    (mu.prod (expMeasure 1)).real
        (cavityNoFocalEvent H C hazard partnerAge i t) =
      integral (μ := mu) (fun omega => Real.exp
        (-cumulativeCavityKilling H C hazard partnerAge i omega t)) /\
    (mu.prod (expMeasure 1)).real
        (cavityNoFocalEvent H C hazard partnerAge i t) =
      targetHazardSurvival hazard i t *
        integral (μ := mu) (fun omega => Real.exp
          (-cumulativeCavityFluctuation H C hazard partnerAge i omega t)) := by
  constructor
  · exact cavity_product_survival_eq_feynmanKac mu H C hazard partnerAge i t
      hMeasurable hKilling
  · rw [cavity_product_survival_eq_feynmanKac mu H C hazard partnerAge i t
      hMeasurable hKilling]
    exact exact_cavity_survival_factorization mu H C hazard partnerAge i t
      hTarget hFluctuation

end Renewal
