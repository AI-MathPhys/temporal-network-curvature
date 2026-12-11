"""SHA-256 protocol and pre-execution prediction locking utilities.

Guarantees that predictions, calibration parameters, and schedules are serialized
and hashed *before* held-out confirmation runs are executed.
"""
from __future__ import annotations

import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


def canonical_sha256(payload: dict[str, Any]) -> str:
    """Compute deterministic SHA-256 digest of a JSON-serializable dictionary."""
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def freeze_prediction_artifact(
    payload: dict[str, Any],
    output_path: Path | str,
    *,
    programme: str,
    protocol_version: str = "1.0.0",
) -> dict[str, Any]:
    """Write a frozen pre-execution prediction manifest with its SHA-256 digest."""
    out = Path(output_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    body = {
        "programme": programme,
        "protocol_version": protocol_version,
        "frozen_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "payload": payload,
    }
    digest = canonical_sha256(body["payload"])
    envelope = {
        **body,
        "payload_sha256": digest,
    }
    out.write_text(json.dumps(envelope, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return envelope


def verify_prediction_artifact(path: Path | str) -> tuple[bool, dict[str, Any]]:
    """Verify integrity of a frozen prediction artifact against its stored SHA-256 digest."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    expected = str(data.get("payload_sha256", ""))
    actual = canonical_sha256(data["payload"])
    return (expected == actual), data
