"""Temporal Network Curvature: mathematical library and reproducibility suite.

Accompanying:
    A. Pelissier, "A curvature principle governs spreading in temporal networks"
"""
from __future__ import annotations

__version__ = "1.0.0"

from .anonymize import anonymize_shard, verify_anonymized_shard
from .coarsening import log_hazard_gap
from .multiplicity import (
    abel_efficiency_difference,
    build_psi_tables,
    classify_dominance,
    discrete_second_difference,
    extract_source_dyad_counts,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_curvature,
    threshold_response,
)
from .paths import RepoPaths, get_paths
from .shards import build_shard_index, compute_mu, load_shard, make_csr, timestamp_shuffle
from .strict_time import (
    certified_envelope_hetero_strict,
    certify_policy_ordering,
    contagion_group_unit_strict,
    contagion_simple_hetero_strict,
    contagion_simple_strict,
    exact_twohop_and_bounds_hetero_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_hetero_strict,
    temporal_dmp_si_strict,
)
from .twohop import (
    cascade_distinct_partner_rhit,
    cascade_same_partner_rhit,
    causal_two_step_sweep_legacy,
    coincidence_cascade,
    contagion_simple,
    exact_twohop_operator,
    exact_twohop_with_certified_ub,
    finite_n_closure,
    n_master_exact_g3,
    temporal_dmp_si,
)

__all__ = [
    "__version__",
    "RepoPaths",
    "get_paths",
    "load_shard",
    "make_csr",
    "compute_mu",
    "timestamp_shuffle",
    "build_shard_index",
    "rank_tail_spectrum",
    "discrete_second_difference",
    "threshold_response",
    "build_psi_tables",
    "threshold_curvature",
    "local_efficiency_per_contact",
    "abel_efficiency_difference",
    "classify_dominance",
    "extract_source_dyad_counts",
    "contagion_simple_strict",
    "contagion_simple_hetero_strict",
    "contagion_group_unit_strict",
    "exact_twohop_and_bounds_strict",
    "exact_twohop_and_bounds_hetero_strict",
    "temporal_dmp_si_strict",
    "temporal_dmp_si_hetero_strict",
    "certified_envelope_hetero_strict",
    "certify_policy_ordering",
    "exact_twohop_operator",
    "exact_twohop_with_certified_ub",
    "temporal_dmp_si",
    "causal_two_step_sweep_legacy",
    "finite_n_closure",
    "n_master_exact_g3",
    "contagion_simple",
    "cascade_same_partner_rhit",
    "cascade_distinct_partner_rhit",
    "coincidence_cascade",
    "log_hazard_gap",
    "anonymize_shard",
    "verify_anonymized_shard",
]
