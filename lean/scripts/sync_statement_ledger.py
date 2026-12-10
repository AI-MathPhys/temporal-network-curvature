#!/usr/bin/env python3
"""Normalize the CSV ledger and mirror it exactly into JSON."""

from __future__ import annotations

import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CSV_PATH = ROOT / "Artifacts" / "statement_status.csv"
JSON_PATH = ROOT / "Artifacts" / "supplement_statement_ledger.json"
LEAN_PATH = ROOT / "Renewal" / "AllStatements.lean"

MODULE_BY_IDENTIFIER = {
    "Renewal.static_mean_preservation": "Renewal.Balancing",
    "Renewal.corrected_cavity_mean_formula": "Renewal.CavityMean",
    "Renewal.integrated_cavity_mean_bound": "Renewal.CavityMean",
    "Renewal.exact_cavity_survival_product": "Renewal.Cavity",
    "Renewal.uniform_survival_fidelity": "Renewal.Fidelity",
    "Renewal.explicit_additive_distortion_floor_from_refractory": "Renewal.Additive",
    "Renewal.functional_infinite_degree_additive_limit": "Renewal.Additive",
    "Renewal.large_order_exponential_marginal_and_selected_rate":
        "Renewal.AdditiveLargeOrder",
    "Renewal.two_endpoint_criterion_iff": "Renewal.Freezing",
    "Renewal.weibull_freezing_criterion": "Renewal.Freezing",
    "Renewal.whole_system_no_event_probability_extended": "Renewal.Freezing",
    "Renewal.hiddenPhaseCovariance_eq_weightedVariance": "Renewal.Memory",
    "Renewal.VarianceCriteria.overlap_corrected_second_moment":
        "Renewal.VarianceCriteria",
    "Renewal.VarianceCriteria.reinforced_inverse_participation_independent":
        "Renewal.VarianceCriteria",
    "Renewal.Concentration.dependencyGraph_twoSidedTail":
        "Renewal.Concentration",
    "Renewal.EmbeddedChain.RewardChain.trajectory_memory_operator_formula":
        "Renewal.EmbeddedChain",
    "Renewal.ResidualMemory.persistent_field_dichotomy_geometric":
        "Renewal.ResidualMemory",
    "Renewal.QSDSwitching.qsd_exact_switching_rate": "Renewal.QSDSwitching",
    "Renewal.FiniteBin.two_age_is_kOne": "Renewal.FiniteBin",
    "Renewal.FiniteBin.finite_bin_stationary_profile": "Renewal.FiniteBin",
    "Renewal.FiniteBin.finiteBinStationaryExpectation_tendsto_capped":
        "Renewal.FiniteBin",
    "Renewal.HamiltonJacobi.finite_bin_hamiltonian_consistency_on_Icc":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.quasipotential_ge_potential_endpoint_gap":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.finiteTimeMinimalAction_antitone_and_tendsto_quasipotential":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.convex_repair_subsolution":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.integral_poisson_tilt_quadratic_gap":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.controlledPath_primal_dual_gap":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.integral_finite_primal_dual_gap_and_calibration":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.explicit_strict_envelope_calibrator_for_profiles":
        "Renewal.HamiltonJacobi",
    "Renewal.HamiltonJacobi.canonical_bridge_action_and_exact_entropy_calibration":
        "Renewal.HamiltonJacobi",
    "Renewal.spinodalDiscriminant_pos_iff": "Renewal.BirthDeath",
    "Renewal.exact_two_age_bistability_threshold": "Renewal.BirthDeath",
    "Renewal.Certificates.k2_barrier_bracket": "Renewal.Certificates.K2",
    "Renewal.StationaryAge.stationary_age_density_observed_hazard_and_L2":
        "Renewal.StationaryAge",
    "Renewal.balancing_feasibility_and_homogeneous_normalization":
        "Renewal.Balancing",
    "Renewal.additive_selfconsistent_contraction": "Renewal.Additive",
    "Renewal.EmbeddedChain.RewardChain.spectral_gap_memory_decay":
        "Renewal.EmbeddedChain",
    "Renewal.EmbeddedChain.RewardChain.two_sided_memory_formula":
        "Renewal.EmbeddedChain",
    "Renewal.EmbeddedChain.RewardChain.lumpable_memory_split":
        "Renewal.EmbeddedChain",
    "Renewal.QSDSwitching.metastable_residence_lower_bound":
        "Renewal.QSDSwitching",
    "Renewal.exact_two_phase_switching_memory": "Renewal.Memory",
    "Renewal.FiniteCTMC.collective_meanHittingTime_formulas":
        "Renewal.FiniteCTMC",
    "Renewal.StationaryLDP.collective_stationary_large_deviation_principle":
        "Renewal.StationaryLDP",
    "Renewal.Collision.elementary_symmetric_collision_bound":
        "Renewal.Collision",
    "Renewal.SwitchingExponent.large_deviation_phase_memory_law":
        "Renewal.SwitchingExponent",
    "Renewal.SwitchingExponent.collective_switching_exponents":
        "Renewal.SwitchingExponent",
    "Renewal.AgeHamiltonian.exact_nonlinear_generator":
        "Renewal.AgeHamiltonian",
    "Renewal.EnvironmentBlind.environmentBlind_exact_renewal":
        "Renewal.EnvironmentBlind",
    "Renewal.ProfileObstruction.no_oneMoment_twoPointHazardHamiltonian_closure":
        "Renewal.ProfileObstruction",
    "Renewal.ProfileObstruction.measureProfile_dispersion_expansion":
        "Renewal.ProfileObstruction",
    "Renewal.ProfileObstruction.exact_contactSet_gap_twoPoint_rigidity":
        "Renewal.ProfileObstruction",
    "Renewal.interaction_order_cutoff": "Renewal.InteractionOrder",
    "Renewal.reset_aware_interaction_order_cutoff": "Renewal.InteractionOrder",
    "Renewal.regularized_weibull_modulus": "Renewal.HazardFamilies",
    "Renewal.hyperexponential_modulus": "Renewal.HazardFamilies",
    "Renewal.AgePDE.derivative_weighted_reset_bound":
        "Renewal.AgePDEContraction",
    "Renewal.TransportReward.exact_signed_block_generator":
        "Renewal.TransportReward",
    "Renewal.RandomGraphTransfer.annealed_to_quenched":
        "Renewal.RandomGraphTransfer",
    "Renewal.PhaseContraction.secant_loss_contraction":
        "Renewal.PhaseContraction",
    "Renewal.regularizedWeibull_resetAware_interaction_criterion":
        "Renewal.HazardFamilies",
    "Renewal.balancedHyperexponential_resetAware_interaction_criterion":
        "Renewal.BalancedHyperexponential",
    "Renewal.AgePDE.explicit_overlap_slack":
        "Renewal.AgePDEContraction",
    "Renewal.EmbeddedChain.RewardChain.collective_mode_criterion":
        "Renewal.EmbeddedChain",
    "Renewal.LinearOverlap.collective_shape_ot":
        "Renewal.LinearOverlap",
    "Renewal.canonical_disjoint_block_fidelity": "Renewal.CanonicalFidelity",
    "Renewal.global_random_fidelity": "Renewal.GlobalFidelity",
    "Renewal.regular_configuration_scaling": "Renewal.GlobalFidelity",
    "Renewal.TransportOptimization.balanced_region_contraction":
        "Renewal.TransportReward",
    "Renewal.PerturbativeMemory.perturbative_local_memory":
        "Renewal.PerturbativeMemory",
    "Renewal.LocalMemoryBounds.graphical_local_memory":
        "Renewal.LocalMemoryBounds",
    "Renewal.LocalMemoryBounds.total_local_memory":
        "Renewal.LocalMemoryBounds",
    "Renewal.LocalMemoryBounds.explicit_one_branch_local_memory_coefficient":
        "Renewal.LocalMemoryBounds",
    "Renewal.LocalMemoryBounds.trigger_defect_coefficient":
        "Renewal.LocalMemoryBounds",
    "Renewal.KernelLipschitz.reward_lipschitz_contraction":
        "Renewal.KernelLipschitz",
    "Renewal.HamiltonJacobi.unique_envelope_zero_root_on_Icc":
        "Renewal.HamiltonJacobi",
    "Renewal.MeasurableDobrushin.dobrushin_transfer":
        "Renewal.MeasurableDobrushin",
    "Renewal.MeasurableDobrushin.stationary_chaos_rate":
        "Renewal.MeasurableDobrushin",
    "Renewal.HomogeneousContraction.sharp_homogeneous_block":
        "Renewal.HomogeneousContraction",
    "Renewal.HomogeneousContraction.sharper_homogeneous_threshold_full":
        "Renewal.HomogeneousContraction",
    "Renewal.PhaseTarget.exact_target_preservation_within_every_measurable_phase":
        "Renewal.PhaseTarget",
    "Renewal.FrozenPhase.frozen_phase_memory":
        "Renewal.FrozenPhase",
    "Renewal.PacketEfronStein.packet_efron_stein_effective_degree":
        "Renewal.PacketEfronStein",
    "Renewal.AgePDE.regularizedWeibull_gluedSlabDensities_decay":
        "Renewal.PDEFamilyContraction",
    "Renewal.AgePDE.balancedHyperexponential_gluedSlabDensities_decay":
        "Renewal.PDEFamilyContraction",
}

NOTES_BY_IDENTIFIER = {
    "Renewal.MeasurableDobrushin.dobrushin_transfer":
        "Kernel-checked on an arbitrary nonempty measurable state space using oscillation-dual probability total variation: one-step kernel defect, Dobrushin contraction, every iterate, and invariant-law perturbation are proved.",
    "Renewal.MeasurableDobrushin.stationary_chaos_rate":
        "Kernel-checked stationary specialization of the measurable Dobrushin theorem, including the displayed (C/d+epsilon)/(1-r) estimate and the explicit O(d^-1) consequence.",
    "Renewal.HomogeneousContraction.sharp_homogeneous_block":
        "Kernel-checked finite uniform-block theorem: positive weighted-coordinate contraction, negativity of the symmetric influence quadratic form, and the explicit b>ma contrast condition are equivalent; the degree-floor bound and exact regular-block optimal margin are proved.",
    "Renewal.HomogeneousContraction.sharper_homogeneous_threshold_full":
        "Kernel-checked reset-aware homogeneous criterion and exact regular-block margin, including recovery of the common/excess threshold at chi=ell and strict improvement for chi<ell.",
    "Renewal.PhaseTarget.exact_target_preservation_within_every_measurable_phase":
        "Kernel-checked on a general measurable phase space: phasewise balancing gives multiplier one, the target conditional survival, a phase-independent interval mean, and zero hidden-phase covariance.",
    "Renewal.FrozenPhase.frozen_phase_memory":
        "Kernel-checked measurable-phase theorem: phasewise invariant directing laws remain frozen at every event index; two emissions are constructed from the product of the same phase kernel, and their covariance at every positive lag is exactly the variance of the phase-dependent conditional mean, with strict positivity iff that mean is not almost surely constant.",
    "Renewal.PacketEfronStein.packet_efron_stein_effective_degree":
        "Kernel-checked for finitely many independent, not necessarily identically distributed measurable packet laws. The proof establishes the independent-copy variance identity, total-variance induction, the sharp one-half sum-of-squared-influences bound, and the exact indexed packet-effective-degree form; conditioning is obtained pointwise by applying the theorem to each regular conditional product law.",
    "Renewal.AgePDE.regularizedWeibull_gluedSlabDensities_decay":
        "Kernel-checked all-time contraction for the global restart-compatible characteristic density under the boxed contrast condition, with the explicit positive regularized-Weibull exponent and its uniform renewal-rate comparison.",
    "Renewal.AgePDE.balancedHyperexponential_gluedSlabDensities_decay":
        "Kernel-checked all-time contraction for the global restart-compatible characteristic density at the exact balanced-hyperexponential exponent; the boxed condition proves strict positivity and the three-body numerical margin is separately checked.",
    "Renewal.HamiltonJacobi.unique_envelope_zero_root_on_Icc":
        "Kernel-checked on the manuscript compact interval from joint continuity on I x [0,infinity), one-sided differentiability at zero, strict convexity, coercivity, and the implicit-function hypotheses; includes continuity, uniqueness, positive uphill velocity, and relative C^k regularity.",
    "Renewal.explicit_additive_distortion_floor_from_refractory":
        "Kernel-checked from the stated refractory and moment hypotheses; path expectations are represented by Bochner integrals.",
    "Renewal.functional_infinite_degree_additive_limit":
        "Kernel-checked compact-uniform limit from an integrable measurable majorant for the functional L1 error.",
    "Renewal.ResidualMemory.persistent_field_dichotomy_geometric":
        "Kernel-checked finite probability-space form of the total-covariance decomposition and geometric conditional-variance error bound.",
    "Renewal.VarianceCriteria.overlap_corrected_second_moment":
        "Kernel-checked finite probability-space covariance inequality underlying the overlap self-averaging criterion.",
    "Renewal.VarianceCriteria.reinforced_inverse_participation_independent":
        "Kernel-checked exact finite inverse-participation variance identity under vanishing off-diagonal covariance.",
    "Renewal.Concentration.dependencyGraph_twoSidedTail":
        "Kernel-checked finite dependency-coloring two-sided Chernoff bound; the companion MGF estimate is dependencyGraph_subgaussian.",
    "Renewal.EmbeddedChain.RewardChain.trajectory_memory_operator_formula":
        "Kernel-checked finite-state trajectory-covariance form of the exact residual-memory operator identity.",
    "Renewal.whole_system_no_event_probability_extended":
        "Kernel-checked extended-intensity no-event formula, including zero survival at infinite cumulative intensity.",
    "Renewal.QSDSwitching.qsd_exact_switching_rate":
        "Kernel-checked finite killed-kernel geometric survival law and exact reciprocal mean exit time.",
    "Renewal.FiniteBin.two_age_is_kOne":
        "Kernel-checked algebraic identification of the K=1 reset and birth rates.",
    "Renewal.FiniteBin.finite_bin_stationary_profile":
        "Kernel-checked normalized finite-bin profile with interior survival products and the terminal-bin correction.",
    "Renewal.FiniteBin.finiteBinStationaryExpectation_tendsto_capped":
        "Kernel-checked stationary-profile convergence suite: normalized expectations converge on every refining fixed-cap mesh; the cap atom vanishes and capped laws converge to the full scaled renewal law; locally uniform finite-bin selection maps transfer every simple continuum root.",
    "Renewal.HamiltonJacobi.finite_bin_hamiltonian_consistency_on_Icc":
        "Kernel-checked capped-interval Hamiltonian consistency with the exact exponential remainder, interval derivative modulus and sup bound, and explicit cancellation of the tail derivative by f'(A)=0.",
    "Renewal.HamiltonJacobi.quasipotential_ge_potential_endpoint_gap":
        "Kernel-checked Hamilton--Jacobi certificate suite: the integrated Fenchel and chain-rule argument gives a pathwise potential-increment lower bound, and taking the conditional infimum yields inf_B Phi - sup_A Phi as a quasipotential lower bound.",
    "Renewal.HamiltonJacobi.finiteTimeMinimalAction_antitone_and_tendsto_quasipotential":
        "Kernel-checked positive-time variational theorem: exact zero-cost equilibrium waiting makes fixed-time minimal actions antitone, and conditional-completeness proves their at-infinity limit equals the variable-time quasipotential. Nonempty fixed-time path classes and a common action lower bound are stated explicitly.",
    "Renewal.HamiltonJacobi.convex_repair_subsolution":
        "Kernel-checked convex repair in an arbitrary real momentum module: mixing a numerical momentum with defect at most epsilon and a strict calibrator of margin sigma by epsilon/(sigma+epsilon) gives an exact Hamilton--Jacobi subsolution.",
    "Renewal.HamiltonJacobi.integral_poisson_tilt_quadratic_gap":
        "Kernel-checked a posteriori gap estimate on an arbitrary measure space: an almost-everywhere logarithmic residual bound gives the exact coefficient exp(R)(1+R)/2 times the weighted residual-square integral. The integrand is identified exactly with the exponentially tilted Poisson primal--dual gap.",
    "Renewal.HamiltonJacobi.controlledPath_primal_dual_gap":
        "Kernel-checked exact controlled-path primal--dual gap on an arbitrary occupation measure, including nonnegativity and the almost-everywhere equality criterion. The admissible-path weak equation is exposed precisely as the identity identifying the boundary/test-field dual with the integrated Poisson dual.",
    "Renewal.HamiltonJacobi.integral_finite_primal_dual_gap_and_calibration":
        "Kernel-checked time-integrated finite-channel primal--dual identity, nonnegative entropy gap and exact almost-everywhere exponential calibration criterion, allowing zero controlled flows. Aging and reset channels are represented by one finite disjoint-union channel type; the finite continuity-equation chain rule is explicit.",
    "Renewal.HamiltonJacobi.explicit_strict_envelope_calibrator_for_profiles":
        "Kernel-checked strict envelope calibrator: strict convexity between the zero momentum and the positive zero-energy root gives strict negativity at every proper positive rescaling; continuity and compactness produce a uniform positive margin, inherited by every profile Hamiltonian dominated by the envelope.",
    "Renewal.HamiltonJacobi.canonical_bridge_action_and_exact_entropy_calibration":
        "Kernel-checked finite classical canonical-bridge theorem: the first canonical equation yields the exponentially tilted admissible control; the canonical p-dot-xdot minus H action equals the Poisson entropy action; the bridge bounds the variational quasipotential; and the canonical chain rule conserves Hamiltonian energy.",
    "Renewal.hyperexponential_modulus":
        "Kernel-checked finite hyperexponential posterior normalization, hazard range, exact derivative as minus posterior variance, Popoviciu derivative bound, bounded-age metric modulus for positive rate contrast, and constant-hazard zero-contrast case.",
    "Renewal.AgePDE.derivative_weighted_reset_bound":
        "Kernel-checked pointwise form of the reset-aware modulus bound: every upper bound C on |q'(s)| min(s,eta^-1) controls the exact positive unmatched-reset drift by C r_eta(a,b). The proof does not require the manuscript's monotonicity assumption.",
    "Renewal.TransportReward.exact_signed_block_generator":
        "Kernel-checked exact finite common/excess coupling generator: simultaneous resets remove precisely the edge disagreement cost and both unmatched reset increments retain their mathematical signs.",
    "Renewal.RandomGraphTransfer.annealed_to_quenched":
        "Kernel-checked real-valued Markov inequality, including the zero annealed-error case.",
    "Renewal.PhaseContraction.secant_loss_contraction":
        "Kernel-checked Banach-space mean-value argument showing that two distinct fixed points force derivative norm at least one somewhere on their segment.",
    "Renewal.LinearOverlap.collective_shape_ot":
        "Kernel-checked finite capacitated transport theorem: a uniform collective incidence mode has zero negative capacity and hence zero reward, while any oppositely signed overlapping edge pair with positive vertex weights supplies an explicit strictly positive feasible reward.",
    "Renewal.regularizedWeibull_resetAware_interaction_criterion":
        "Kernel-checked hazard range, metric modulus, strict reset-aware modulus, displayed interaction threshold, and exact alpha=1/2 coefficient.",
    "Renewal.balancedHyperexponential_resetAware_interaction_criterion":
        "Kernel-checked equal-mixture hazard and derivative, unique positive optimizer x*tanh(x/2)=1, global clipped-profile maximum, strict coefficient theta<1/2, metric and reset-aware moduli, displayed interaction threshold, and exact symbolic three-body improvement.",
    "Renewal.AgePDE.explicit_overlap_slack":
        "Kernel-checked both the pair-dependent common-coordinate lower bound and the fixed-core sunflower lower bound for the residual product reward.",
    "Renewal.EmbeddedChain.RewardChain.collective_mode_criterion":
        "Kernel-checked exact eigenmode/remainder covariance decomposition and its nonzero fixed-lag limit under the manuscript convergence hypotheses.",
    "Renewal.canonical_disjoint_block_fidelity":
        "Kernel-checked canonical disjoint-block specialization and global d^-1 survival-fidelity bound.",
    "Renewal.global_random_fidelity":
        "Kernel-checked finite-horizon/tail split at the canonical logarithmic cumulative-hazard horizon, including an explicit d^-1 consequence.",
    "Renewal.regular_configuration_scaling":
        "Kernel-checked hazard-floor horizon bound, regular geometry exponent arithmetic, and explicit O(d^-1)/o(d^-1) substitutions.",
    "Renewal.TransportOptimization.balanced_region_contraction":
        "Kernel-checked canonical transport drift substitution on the balanced region, including the strict negative-drift clause.",
    "Renewal.PerturbativeMemory.perturbative_local_memory":
        "Kernel-checked bounded-trilinear first-order local-memory expansion with a uniform explicit quadratic remainder.",
    "Renewal.LocalMemoryBounds.graphical_local_memory":
        "Kernel-checked Hilbert-space Cauchy--Schwarz and local-sector contraction estimate.",
    "Renewal.LocalMemoryBounds.total_local_memory":
        "Kernel-checked reducing-sector transfer from the local covariance bound to total residual memory.",
    "Renewal.LocalMemoryBounds.explicit_one_branch_local_memory_coefficient":
        "Kernel-checked first Hoeffding-sector coefficient with explicit remainder and lag-decay bounds.",
    "Renewal.LocalMemoryBounds.trigger_defect_coefficient":
        "Kernel-checked one-coordinate normalized empirical perturbation and fixed-step telescoping bound.",
    "Renewal.KernelLipschitz.reward_lipschitz_contraction":
        "Kernel-checked iterated Kantorovich reward contraction and centered future-reward estimate.",
    "Renewal.exact_two_age_bistability_threshold":
        "Kernel-checked sharp threshold, explicit spinodal points and rates, exactly three equilibria with stable--unstable--stable drift above threshold, and uniqueness at/below threshold and for m=2.",
    "Renewal.StationaryAge.stationary_age_density_observed_hazard_and_L2":
        "Kernel-checked supplied-law stationary-age normalization, reciprocal observed mean hazard, and finite triangular-array L2 convergence.",
    "Renewal.balancing_feasibility_and_homogeneous_normalization":
        "Kernel-checked finite nonnegative-column-cone feasibility characterization together with homogeneous normalization.",
    "Renewal.additive_selfconsistent_contraction":
        "Kernel-checked Banach-contraction form: existence, uniqueness, fixed-point identification, and convergence of every iterate.",
    "Renewal.EmbeddedChain.RewardChain.spectral_gap_memory_decay":
        "Kernel-checked finite weighted-L2 Cauchy--Schwarz decay under the explicitly stated kernel contraction.",
    "Renewal.EmbeddedChain.RewardChain.two_sided_memory_formula":
        "Kernel-checked finite two-sided covariance formula with the backward reward represented in weighted inner-product form.",
    "Renewal.EmbeddedChain.RewardChain.lumpable_memory_split":
        "Kernel-checked exact finite matrix decomposition under the stated reducing-subspace and orthogonality identities.",
    "Renewal.QSDSwitching.metastable_residence_lower_bound":
        "Kernel-checked iteration of the one-step killed-kernel lower bound and the resulting ENNReal geometric-tail mean bound.",
    "Renewal.exact_two_phase_switching_memory":
        "Kernel-checked exact covariance formula for the stationary two-state transition operator with eigenvalue 1-pMinus-pPlus.",
    "Renewal.FiniteCTMC.collective_meanHittingTime_formulas":
        "Kernel-checked operational finite-CTMC expectation: monotone limits of finite-horizon expected holding times satisfy the generator equation and equal the manuscript's upward and downward potential sums.",
    "Renewal.StationaryLDP.collective_stationary_large_deviation_principle":
        "Kernel-checked stationary LDP in the epsilon/eventual form equivalent to the closed-set limsup and open-set liminf bounds, including log(0) = -infinity via EReal.",
    "Renewal.Collision.elementary_symmetric_collision_bound":
        "Kernel-checked finite double-counting proof of 0 <= 1-k!e_k <= choose(k,2)M for any nonnegative upper bound M on normalized weights.",
    "Renewal.SwitchingExponent.large_deviation_phase_memory_law":
        "Kernel-checked two-phase log-sum exponent and stationary phase-amplitude exponent from the switching asymptotics; the positive Maxwell prefactor limit is checked by Renewal.SwitchingExponent.maxwell_phase_amplitude_limit.",
    "Renewal.SwitchingExponent.collective_switching_exponents":
        "Kernel-checked exact floor-index finite-CTMC mean hitting-time exponents throughout the bistable interval, with strict barrier positivity; the paired subexponential switching-probability consequence is checked by Renewal.SwitchingExponent.collective_switching_probability_exponents_of_comparison.",
    "Renewal.AgeHamiltonian.exact_nonlinear_generator":
        "Kernel-checked exact finite empirical identity d^-1 exp(-dF) L exp(dF): the transport term and every reset increment reduce to the manuscript Hamiltonian, pointwise in the empirical configuration.",
    "Renewal.EnvironmentBlind.environmentBlind_exact_renewal":
        "Kernel-checked deterministic-clock theorem: independent identically distributed exponential thresholds yield iid focal intervals, the exact integrated-intensity survival law, and zero covariance at every positive lag; constant intensity gives the Poisson survival formula.",
    "Renewal.ProfileObstruction.no_oneMoment_twoPointHazardHamiltonian_closure":
        "Kernel-checked finite witness to the full no-closure claim: on every nondegenerate interval of hazard values, two equal-weight laws have the same mean but distinct second momentum derivatives for the exact exponential-reset Hamiltonian. The theorem allows an arbitrary linear transport term and any feedback multiplier nonzero on the interval.",
    "Renewal.ProfileObstruction.measureProfile_dispersion_expansion":
        "Kernel-checked measure-valued expansion for arbitrary finite profile measures: equal mean hazard gives the exact difference of complete first-profile coefficients plus one-half theta-squared times the feedback-weighted cubic profile-moment difference, with an integrated O(theta^3) remainder. The required Bochner integrability conditions are explicit.",
    "Renewal.ProfileObstruction.exact_contactSet_gap_twoPoint_rigidity":
        "Kernel-checked exact affine-envelope gap identity for arbitrary probability laws, zero-gap equivalence with full contact-set mass, and uniqueness of the exact barycentric two-point law when the supporting line has two distinct contacts.",
    "Renewal.interaction_order_cutoff":
        "Kernel-checked canonical positive cutoff root and uniqueness, reduction of the common/excess condition from the manuscript's relative hazard bounds, the elementary 1/(3m) sufficient bound, construction and uniqueness of W(1), and convergence m*delta_m to W(1).",
    "Renewal.reset_aware_interaction_order_cutoff":
        "Kernel-checked reset-aware canonical positive root, exact iff threshold, elementary 1/[3(m-1+theta)] sufficient bound, convergence m*delta_(m,theta) to W(1), and strict improvement over the common/excess cutoff for theta < 1.",
    "Renewal.regularized_weibull_modulus":
        "Kernel-checked regularized-Weibull hazard range on nonnegative ages, exact derivatives of both real-power branches, the derivative magnitude bound Delta*|alpha-1|/tau, and bounded-age metric modulus at most Delta for eta=|alpha-1|/tau.",
}

FIELDS = ["kind", "title", "source_label", "source_line", "status",
          "lean_identifier", "module", "dependencies", "notes",
          "certificate_artifacts"]


def normalize(row: dict[str, str]) -> dict[str, str]:
    old_status = row.get("status", "")
    lean_id = row.get("leanName", row.get("lean_identifier", "")).strip()
    if old_status in {"analyticInterface", "conditional_interface"}:
        status = "conditional_interface"
        module = "Renewal.Interfaces.Analytic"
        dependencies = "Explicit analytic interface(s) stated in the supplement"
        notes = "Conditional paper statement; no corresponding kernel proof is claimed."
        artifacts = ""
    elif old_status in {"computerCertificate", "computer_certified"} and lean_id:
        status = "computer_certified"
        module = MODULE_BY_IDENTIFIER[lean_id]
        dependencies = "Externally validated interval bounds supplied as BarrierCertificate"
        notes = "Lean checks the rational bracket implication; external interval traces remain outside the kernel."
        artifacts = "Renewal/Certificates/K2.lean"
    elif old_status in {"proved"} and lean_id:
        status = "proved"
        module = MODULE_BY_IDENTIFIER.get(
            lean_id, row.get("module", "").strip())
        dependencies = "mathlib"
        notes = NOTES_BY_IDENTIFIER.get(
            lean_id,
            row.get("notes", "").strip()
            or "Kernel-checked theorem in the named module.")
        artifacts = ""
    else:
        status = "statement_encoded"
        module = "Renewal.AllStatements"
        dependencies = "Source statement ledger"
        notes = "Statement is mapped and classified, but no matching Lean theorem is implemented."
        artifacts = ""
        lean_id = ""
    return {
        "kind": row["kind"].strip(),
        "title": row["title"].strip(),
        "source_label": row.get("label", row.get("source_label", "")).strip(),
        "source_line": row.get("line", row.get("source_line", "")).strip(),
        "status": status,
        "lean_identifier": lean_id,
        "module": module,
        "dependencies": dependencies,
        "notes": notes,
        "certificate_artifacts": artifacts,
    }


def main() -> None:
    with CSV_PATH.open(encoding="utf-8", newline="") as handle:
        rows = [normalize(row) for row in csv.DictReader(handle)]
    with CSV_PATH.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    JSON_PATH.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean = LEAN_PATH.read_text(encoding="utf-8")
    lean = lean.replace(".analyticInterface", ".conditionalInterface")
    lean = lean.replace(".computerCertificate", ".computerCertified")
    lean = lean.replace('status := .proved, leanName := ""',
                        'status := .statementEncoded, leanName := ""')
    lean = lean.replace('status := .computerCertified, leanName := ""',
                        'status := .statementEncoded, leanName := ""')
    LEAN_PATH.write_text(lean, encoding="utf-8")
    print(f"Synchronized {len(rows)} statement records.")


if __name__ == "__main__":
    main()
