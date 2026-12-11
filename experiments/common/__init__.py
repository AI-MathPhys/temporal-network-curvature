"""Shared experimental framework across physical wireless, Robotarium, and distributed GossipSub programmes.

Provides a unified event schema (preserving both failed and successful attempts),
pooled interaction-rank spectra, response-curvature functionals, causal two-hop
evaluators, cryptographic prediction locks, paired statistical tests, and
publication figure helpers.
"""
from .event_schema import EventRecord, EventStream, load_event_stream, save_event_stream
from .rank_spectrum import (
    compute_dyad_rank_spectrum,
    compute_receiver_window_rank_spectrum,
    rank_tail_spectrum,
    summarize_exposure_concentration,
)
from .response_curvature import (
    capacity_clipping_response,
    empirical_gaussian_localization_response,
    marginal_delivery_benefit,
    predict_abel_delta,
    predict_capacity_admission,
    single_hit_response,
    summarize_response_curvature,
)
from .twohop import compute_event_stream_twohop, event_stream_to_csr
from .prediction_lock import freeze_prediction_artifact, verify_prediction_artifact
from .statistics import (
    calibration_diagnostics,
    interaction_contrast_test,
    paired_bootstrap_ci,
    paired_wilcoxon_summary,
)

__all__ = [
    "EventRecord",
    "EventStream",
    "load_event_stream",
    "save_event_stream",
    "compute_dyad_rank_spectrum",
    "compute_receiver_window_rank_spectrum",
    "rank_tail_spectrum",
    "summarize_exposure_concentration",
    "capacity_clipping_response",
    "empirical_gaussian_localization_response",
    "marginal_delivery_benefit",
    "predict_abel_delta",
    "predict_capacity_admission",
    "single_hit_response",
    "summarize_response_curvature",
    "compute_event_stream_twohop",
    "event_stream_to_csr",
    "freeze_prediction_artifact",
    "verify_prediction_artifact",
    "calibration_diagnostics",
    "interaction_contrast_test",
    "paired_bootstrap_ci",
    "paired_wilcoxon_summary",
]
