"""Tests for privacy-preserving shard anonymization and dynamical invariance."""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest

from temporal_curvature.anonymize import anonymize_shard, verify_anonymized_shard
from temporal_curvature.shards import compute_mu, load_shard


def test_anonymize_dyadic_shard_strips_pii_and_preserves_dynamics(tmp_path: Path):
    src_npz = tmp_path / "raw_dyadic.npz"
    dst_npz = tmp_path / "anon_dyadic.npz"

    raw_meta = {
        "dataset_id": "test:synthetic-email",
        "title": "Synthetic Contact Stream",
        "repository": "UnitTest",
        "domain": "human",
        "time_origin_unix": 1700000000,
        "raw_paths": ["/home/alice/private/raw_emails.csv"],
        "readme_excerpt": "Contact alice@example.com for raw logs",
    }
    np.savez_compressed(
        src_npz,
        time=np.array([100.0, 102.5, 105.0, 109.0, 111.0], dtype=np.float64),
        end=np.array([101.0, 103.5, 106.0, 110.0, 112.0], dtype=np.float64),
        src=np.array([10, 10, 20, 30, 10], dtype=np.int64),
        dst=np.array([20, 30, 30, 10, 20], dtype=np.int64),
        weight=np.ones(5, dtype=np.float32),
        layer=np.zeros(5, dtype=np.int32),
        phase=np.zeros(5, dtype=np.int32),
        event_ptr=np.empty(0, dtype=np.int64),
        event_nodes=np.empty(0, dtype=np.int64),
        event_roles=np.empty(0, dtype=np.int32),
        node_external_id=np.array(["alice@example.com", "bob@example.com", "carol@example.com"]),
        layer_labels=np.array(["alice@example.com"]),
        phase_labels=np.array(["baseline"]),
        metadata_json=np.array(json.dumps(raw_meta)),
    )

    rep = anonymize_shard(src_npz, dst_npz, dataset_id="test:synthetic-email", license_spdx="CC0-1.0", verify=True)
    assert rep["n_events"] == 5
    assert rep["n_nodes"] == 3

    z = np.load(dst_npz, allow_pickle=False)
    assert z["node_external_id"].size == 0
    assert z["time"][0] == 0.0
    assert z["end"][0] == 1.0
    assert "@" not in str(z["layer_labels"].tolist())
    meta = json.loads(str(z["metadata_json"].item()))
    assert meta["anonymized"] is True
    assert meta["license_spdx"] == "CC0-1.0"
    assert "raw_paths" not in meta
    assert "time_origin_unix" not in meta
    assert "readme_excerpt" not in meta

    # Verify mu invariance
    s1 = load_shard(src_npz)
    s2 = load_shard(dst_npz)
    assert s1 is not None and s2 is not None
    assert np.isclose(compute_mu(s1["time"], s1["ptr"], s1["flat"]), compute_mu(s2["time"], s2["ptr"], s2["flat"]))


def test_verify_rejects_unstripped_external_ids(tmp_path: Path):
    bad_npz = tmp_path / "bad.npz"
    np.savez_compressed(
        bad_npz,
        time=np.array([0.0, 1.0], dtype=np.float64),
        src=np.array([0, 1], dtype=np.int64),
        dst=np.array([1, 0], dtype=np.int64),
        node_external_id=np.array(["user_42", "user_99"]),
        metadata_json=np.array(json.dumps({"dataset_id": "bad"})),
    )
    with pytest.raises(AssertionError, match="node_external_id"):
        verify_anonymized_shard(bad_npz, bad_npz)
