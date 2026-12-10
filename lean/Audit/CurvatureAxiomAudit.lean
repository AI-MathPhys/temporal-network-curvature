import Curvature

/-!
# Axiom & Sorry Audit for `Curvature` (All Manuscript Theorems)

Running `lake env lean Audit/CurvatureAxiomAudit.lean` verifies that EVERY formal theorem,
lemma, proposition, and corollary in *"A curvature principle governs spreading in temporal
networks"* depends strictly on Lean's standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`) with ZERO `sorryAx` and ZERO custom axioms.
-/

-- 1. Lemma lem:rank_response
#print axioms Curvature.FiniteContactEnsemble.marginal_response_representation

-- 2. Theorem thm:spectrum (finite, difference, normalized, countable, concave scope, oscillatory counterexample)
#print axioms Curvature.FiniteContactEnsemble.multiplicity_spectrum_representation
#print axioms Curvature.FiniteContactEnsemble.multiplicity_spectrum_difference
#print axioms Curvature.CountableContactEnsemble.multiplicity_spectrum_representation_countable
#print axioms Curvature.nonneg_concave_second_diff_summable
#print axioms Curvature.oscillatoryKernel_abs_secondDiff
#print axioms Curvature.two_mul_sum_posExcess

-- 3. Theorem thm:ordering & Crossing-Spectra Corollary
#print axioms Curvature.capacity_clipping_efficiency
#print axioms Curvature.multiplicity_ordering_iff
#print axioms Curvature.multiplicity_ordering_efficiency_iff
#print axioms Curvature.crossing_spectra_opposite_orderings
#print axioms Curvature.equal_spectra_equal_response

-- 4. Proposition prop:rhit & 6-contact canonical reversal
#print axioms Curvature.single_hit_curvature_neg
#print axioms Curvature.single_hit_efficiency_bounds
#print axioms Curvature.rhit_first_diff
#print axioms Curvature.rhit_curvature_formula
#print axioms Curvature.rhit_curvature_zero_below_support
#print axioms Curvature.rhit_curvature_sign_boundary
#print axioms Curvature.six_contact_reversal_example

-- 5. Lemma lem:first_exposure, Theorem thm:twohop, Proposition prop:factorization
#print axioms Curvature.TemporalGraph.first_exposure_escape_explicit
#print axioms Curvature.TemporalGraph.streaming_twohop_recurrence
#print axioms Curvature.TemporalGraph.batch_twohop_recurrence
#print axioms Curvature.three_node_twohop_counterexample
#print axioms Curvature.TemporalGraph.exact_twohop_reachability
#print axioms Curvature.branching_saturation_decomposition

-- 6. Theorem thm:certified
#print axioms Curvature.phiUpdate_eq_min
#print axioms Curvature.phiUpdate_mono
#print axioms Curvature.boole_independent_update
#print axioms Curvature.CertifiedStepSpec.prob_reach_le_aBar
#print axioms Curvature.CertifiedStepSpec.prob_long_le_fBar
#print axioms Curvature.certified_multihop_sandwich
#print axioms Curvature.certified_spreading_reversal
#print axioms Curvature.TemporalGraph.OpenWalkIn.exists_simplePath
#print axioms Curvature.TemporalGraph.fullReachEvent_iff_stageReach
#print axioms Curvature.TemporalGraph.reachLe2Event_iff_simple12
#print axioms Curvature.TemporalGraph.certified_multihop_sandwich_exact
#print axioms Curvature.TemporalGraph.certified_spreading_reversal_exact

-- 7. Theorem thm:obs_renorm & cavity-survival quadratic bound
#print axioms Curvature.logHazardGap_shift_invariant
#print axioms Curvature.logHazardGap_nonneg_and_zero_iff
#print axioms Curvature.softmax_hessian_quadForm_eq_var
#print axioms Curvature.logHazardGap_support_ineq
#print axioms Curvature.conditional_contraction_log_hazard_measure
#print axioms Curvature.static_poisson_gap_pos
#print axioms Curvature.cavity_survival_variance_bound

-- 8. Supplementary Part G: Domain extensions & information-theoretic limits
#print axioms Curvature.multipool_shared_wave_deriv_zero
#print axioms Curvature.multipool_shared_wave_sign_reversal
#print axioms Curvature.xor_markov_flip_probability
#print axioms Curvature.zero_pair_correlation_collective_tail
#print axioms Curvature.bayesLoss_concave
#print axioms Curvature.bayesValue_nonneg
#print axioms Curvature.binary_entropy_eq_integral_bayesLoss
#print axioms Curvature.bernstein_ellipse_excursion_le_one
