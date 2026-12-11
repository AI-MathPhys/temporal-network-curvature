"""Unit and artifact-integrity tests for the three physical & distributed experimental programmes."""
from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import numpy as np

from experiments.common import (
    EventRecord,
    EventStream,
    compute_dyad_rank_spectrum,
    compute_receiver_window_rank_spectrum,
    empirical_gaussian_localization_response,
    marginal_delivery_benefit,
    predict_abel_delta,
    predict_capacity_admission,
    single_hit_response,
    summarize_response_curvature,
    verify_prediction_artifact,
)
from experiments.physical_robotarium.encounter_detector import ProximityEncounterDetector
from experiments.physical_wireless.deploy import build_iotlab_commands


def test_common_curvature_and_clipping_identities():
    psi1 = single_hit_response(0.5, 10)
    abel = predict_abel_delta(np.array([3, 3]), np.ones(6, dtype=np.int64), psi1)
    assert abel["identity_abs_error"] < 1e-12
    assert abel["abel_delta"] < 0.0  # Concave response penalizes concentration

    psi_b = empirical_gaussian_localization_response(8, sigma=0.32, radius_tol=0.28, min_confidence_obs=3)
    curv_b = summarize_response_curvature(psi_b)
    assert curv_b["regime"] == "s_shaped_mixed_curvature"
    assert psi_b[2] == 0.0 and psi_b[3] > 0.5

    # Exact capacity clipping eta_K = 1 - L_recv(K)
    counts = np.array([1, 2, 4, 5], dtype=np.int64)
    assert abs(predict_capacity_admission(counts, 2) - (1 + 2 + 2 + 2) / 12.0) < 1e-12
    assert abs(marginal_delivery_benefit(0.4, 2) - 0.4 * (0.6 ** 2)) < 1e-12


def test_event_schema_and_receiver_window_spectrum():
    stream = EventStream([
        EventRecord("exp", "r1", "cond", 0.01, "p0", "p1", "admission", "m1", True, 512.0),
        EventRecord("exp", "r1", "cond", 0.02, "p2", "p1", "admission", "m2", True, 512.0),
        EventRecord("exp", "r1", "cond", 0.03, "p3", "p1", "rejection", "m3", False, 512.0),
    ])
    audit = stream.audit_failed_attempt_retention()
    assert audit["retains_failures"] is True
    assert audit["n_failure"] == 1
    arr_rw, L_rw = compute_receiver_window_rank_spectrum(stream.records, window_sec=0.05, m_max=4)
    assert arr_rw.tolist() == [3]
    assert abs((1.0 - L_rw[1]) - (2.0 / 3.0)) < 1e-12
    arr_d, _ = compute_dyad_rank_spectrum(stream.records, m_max=4)
    assert int(arr_d.sum()) == 3


def test_robotarium_episode_hysteresis_not_frame_counted():
    det = ProximityEncounterDetector(n_robots=2, encounter_radius_m=0.28, min_duration_s=0.30, separation_radius_m=0.34, time_step_s=0.033)
    close = np.array([[0.0, 0.22], [0.0, 0.0], [0.0, np.pi]])
    mid = np.array([[0.0, 0.31], [0.0, 0.0], [0.0, np.pi]])    # between 0.28 and 0.34 -> must NOT reset
    far = np.array([[0.0, 0.45], [0.0, 0.0], [0.0, np.pi]])    # >= 0.34 -> resets cleanly

    triggers = []
    for k in range(30):
        triggers.extend(det.update(close, k * 0.033))
    assert len(triggers) == 1  # Continuous proximity = 1 episode, never 30 frames

    for k in range(30, 45):
        triggers.extend(det.update(mid, k * 0.033))
    for k in range(45, 65):
        triggers.extend(det.update(close, k * 0.033))
    assert len(triggers) == 1  # Still same episode because hysteresis not cleared

    for k in range(65, 75):
        triggers.extend(det.update(far, k * 0.033))
    for k in range(75, 95):
        triggers.extend(det.update(close, k * 0.033))
    assert len(triggers) == 2  # New episode after clearing separation threshold


def test_wireless_and_programme_prediction_locks_and_artifacts():
    cmds = build_iotlab_commands(name="test", n_nodes=16, duration_min=60, firmware_elf="curvature.elf")
    assert len(cmds) == 2 and "iotlab-profile" in cmds[0][0]

    for rel in (
        "experiments/physical_wireless/results/frozen_predictions_expB.json",
        "experiments/physical_robotarium/simulator_runs/frozen_predictions_robotarium.json",
        "experiments/distributed_gossipsub/results/frozen_predictions_fabric.json",
    ):
        fp = REPO_ROOT / rel
        assert fp.exists(), f"Missing frozen prediction artifact: {fp}"
        ok, _ = verify_prediction_artifact(fp)
        assert ok, f"SHA-256 mismatch on {fp}"

    w = json.loads((REPO_ROOT / "experiments/physical_wireless/results/wireless_summary.json").read_text())
    r = json.loads((REPO_ROOT / "experiments/physical_robotarium/simulator_runs/robotarium_summary.json").read_text())
    g = json.loads((REPO_ROOT / "experiments/distributed_gossipsub/results/gossipsub_summary.json").read_text())
    assert w["exp_a_total_trials"] == 270
    assert w["exp_b_total_trials"] == 400
    assert r["total_trials"] == 360
    assert g["exact_clipping_identity_max_err"] < 1e-12


def test_live_fit_iotlab_grenoble_m3_hardware_artifacts():
    hw_dir = REPO_ROOT / "experiments/physical_wireless/results_hardware"
    summary_path = hw_dir / "wireless_hardware_summary.json"
    assert summary_path.exists(), f"Missing live hardware summary: {summary_path}"
    hw = json.loads(summary_path.read_text())

    assert hw["execution_mode"] == "live_fit_iotlab_grenoble_m3"
    assert hw["exp_a_iotlab_exp_id"] == 463400
    assert hw["exp_a_total_trials"] == 108
    assert hw["exp_a_full_participation_trials"] == 108
    assert hw["exp_a_oml_nodes_monitored"] == 17
    assert hw["exp_a_staggered_vs_synchronized_delivery"]["mean_diff"] > 0.20
    assert hw["exp_a_staggered_vs_synchronized_energy_eff"]["mean_diff"] > 10.0

    assert hw["exp_b_n_topologies"] == 4
    assert hw["exp_b_total_runs"] == 120
    assert hw["exp_b_sent_confirmed_all"] is True
    assert hw["exp_b_oml_coverage_all"] is True
    assert hw["exp_b_prediction_locks_all_verified"] is True
    assert hw["exp_b_prediction_calibration"]["r"] > 0.999
    assert hw["event_schema_audit"]["retains_failures"] is True

    # Independently re-verify all 4 per-topology SHA-256 frozen prediction locks on disk (Exp B1)
    for t_idx in range(4):
        lock_fp = hw_dir / f"hw_exp_b_topo{t_idx}_frozen_lock.json"
        assert lock_fp.exists(), f"Missing live Exp B SHA-256 lock: {lock_fp}"
        ok, _ = verify_prediction_artifact(lock_fp)
        assert ok, f"SHA-256 mismatch on {lock_fp}"

    # Follow-Up 1 (Exp B2: physical co-channel burst interference & transitional links)
    b2 = hw["exp_b2_burst"]
    assert b2["total_runs"] == 120
    assert b2["oml_coverage_all"] is True
    assert b2["prediction_locks_all_verified"] is True
    assert b2["link_topology_stats"]["intermediate_fraction"] > 0.70
    assert b2["contrasts"]["curvature_vs_round_robin_deliv_per_j"]["mean_diff"] > 0.5
    assert b2["contrasts"]["curvature_vs_strength_round_robin_ack_per_sent"]["wilcoxon_p"] < 1e-5
    assert b2["event_schema_audit"]["retains_failures"] is True
    for t_idx in range(3):
        lock_fp = hw_dir / f"hw_exp_b2_topo{t_idx}_frozen_lock.json"
        assert lock_fp.exists()
        ok, _ = verify_prediction_artifact(lock_fp)
        assert ok, f"SHA-256 mismatch on {lock_fp}"

    # Follow-Up 2 (Exp B3: live physical 2-hop multi-hop forwarding across ~30 m corridors)
    b3 = hw["exp_b3_twohop"]
    assert b3["total_runs"] == 90
    assert b3["oml_coverage_all"] is True
    assert b3["prediction_locks_all_verified"] is True
    assert b3["total_hop2_rx_frames"] > 30000
    assert b3["contrasts"]["curv2_vs_curvature_1hop_hop2_only"]["wilcoxon_p"] < 0.05
    assert b3["contrasts"]["curv2_vs_round_robin_hop2_only"]["wilcoxon_p"] < 0.05
    assert b3["prediction_calibration"]["sign_accuracy"] > 0.90
    for t_idx in range(3):
        lock_fp = hw_dir / f"hw_exp_b3_topo{t_idx}_frozen_lock.json"
        assert lock_fp.exists()
        ok, _ = verify_prediction_artifact(lock_fp)
        assert ok, f"SHA-256 mismatch on {lock_fp}"
