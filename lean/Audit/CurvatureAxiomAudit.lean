import Curvature

/-!
# Audit of the complete library

The named checks below keep the manuscript entry points stable. The command
at the end independently inspects every theorem in every imported project
module, including private lemmas and generated helpers.
-/

-- Part A. The countable comparison also covers unbounded multiplicities.
#print axioms Curvature.CountableContactEnsemble.pooled_marginal
#print axioms Curvature.CountableContactEnsemble.multiplicity_spectrum_representation_countable
#print axioms Curvature.CountableContactEnsemble.integrable_difference
#print axioms Curvature.CountableContactEnsemble.ordering_iff
#print axioms Curvature.CountableContactEnsemble.normalized_ordering
#print axioms Curvature.CountableContactEnsemble.crossing_spectra
#print axioms Curvature.CountableContactEnsemble.response_distance
#print axioms Curvature.CountableContactEnsemble.response_equivalence
#print axioms Curvature.CountableContactEnsemble.equal_spectra_equal_response
#print axioms Curvature.IsSpectralContrast.attained
#print axioms Curvature.single_hit_curvature_neg
#print axioms Curvature.rhit_curvature_formula
#print axioms Curvature.rhit_curvature_zero_below_support
#print axioms Curvature.rhit_curvature_sign_boundary

-- Part C. Start at the schedule, including for heterogeneous rates.
#print axioms Curvature.TemporalGraph.first_exposure_escape_explicit
#print axioms Curvature.TemporalGraph.transmission_at_time
#print axioms Curvature.TemporalGraph.exact_twohop_reachability
#print axioms Curvature.branching_saturation_decomposition
#print axioms Curvature.TemporalGraph.certified_multihop_sandwich_exact
#print axioms Curvature.TemporalGraph.certified_spreading_reversal_exact
#print axioms Curvature.certified_sandwich_ensemble_average
#print axioms Curvature.log_contrast_bounds
#print axioms Curvature.log_contrast_midpoint
#print axioms Curvature.interval_minimax
#print axioms Curvature.two_hop_log_residual
#print axioms Curvature.TemporalGraph.endpoint_reach_certificate
#print axioms Curvature.ReachScenario.policy_order
#print axioms Curvature.ReachScenario.weighted_bounds
#print axioms Curvature.ReachScenario.log_interval

-- Parts E and H.
#print axioms Curvature.conditional_contraction_log_hazard_measure
#print axioms Curvature.logHazardGap_shift_invariant
#print axioms Curvature.capacity_regret_attained

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Curvature).isPrefixOf name then
      modules := modules + 1
      for entry in data.constants do
        match entry with
        | .axiomInfo info => throwError "Local axiom {info.name} in {name}"
        | .thmInfo info =>
          total := total + 1
          for dep in ← collectAxioms info.name do
            unless allowed.contains dep do
              throwError "{info.name} in {name} depends on {dep}"
        | _ => pure ()
  if total == 0 then throwError "No project theorems were checked"
  logInfo m!"Checked {total} theorem declarations across {modules} modules, including generated helpers."
