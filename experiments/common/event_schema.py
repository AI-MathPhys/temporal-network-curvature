"""Common event schema shared across FIT IoT-LAB, Robotarium, and FABRIC GossipSub programmes.

Crucially retains BOTH failed and successful interaction attempts so downstream
analyses can separate exposure concentration (lost opportunities) from
nonlinear response saturation.
"""
from __future__ import annotations

import csv
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Iterable

VALID_EVENT_TYPES = frozenset({
    "attempt",
    "encounter",
    "admission",
    "delivery",
    "response",
    "rejection",
    "navigation_arrival",
})

SCHEMA_FIELDS = (
    "experiment_id",
    "run_id",
    "condition",
    "timestamp",
    "sender_id",
    "receiver_id",
    "event_type",
    "message_id",
    "success",
    "resource_cost",
)


@dataclass(slots=True)
class EventRecord:
    """Single calibrated interaction event across any experimental platform.

    Fields
    ------
    experiment_id : str
        Platform experiment identifier (e.g. ``iotlab_expB``, ``robotarium_sim``, ``gossipsub_f1``).
    run_id : str
        Independent trial identifier (the primary statistical replication unit).
    condition : str
        Assigned experimental intervention label.
    timestamp : float
        Calibrated event time in seconds relative to trial start.
    sender_id : str
        Originating wireless node, robot, or GossipSub peer.
    receiver_id : str
        Target recipient device, robot, or peer.
    event_type : str
        One of ``attempt``, ``encounter``, ``admission``, ``delivery``, ``response``,
        ``rejection``, ``navigation_arrival``.
    message_id : str
        Unique information unit identifier (or ``""`` when not applicable).
    success : bool
        Observed binary outcome (must retain both ``True`` and ``False``).
    resource_cost : float
        Measured physical or communication cost (joules, bytes, or meters).
    metadata : dict[str, Any]
        Optional platform-specific fields (e.g. duration_s, rssi_dbm, latency_ms, window_idx).
    """

    experiment_id: str
    run_id: str
    condition: str
    timestamp: float
    sender_id: str
    receiver_id: str
    event_type: str
    message_id: str = ""
    success: bool = False
    resource_cost: float = 0.0
    metadata: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.event_type not in VALID_EVENT_TYPES:
            raise ValueError(
                f"Invalid event_type={self.event_type!r}; expected one of {sorted(VALID_EVENT_TYPES)}"
            )
        self.timestamp = float(self.timestamp)
        self.success = bool(self.success)
        self.resource_cost = float(self.resource_cost)
        self.sender_id = str(self.sender_id)
        self.receiver_id = str(self.receiver_id)
        self.message_id = str(self.message_id)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "EventRecord":
        meta = data.get("metadata") or {}
        if isinstance(meta, str):
            meta = json.loads(meta) if meta else {}
        return cls(
            experiment_id=str(data["experiment_id"]),
            run_id=str(data["run_id"]),
            condition=str(data["condition"]),
            timestamp=float(data["timestamp"]),
            sender_id=str(data["sender_id"]),
            receiver_id=str(data["receiver_id"]),
            event_type=str(data["event_type"]),
            message_id=str(data.get("message_id", "")),
            success=bool(data["success"]) if isinstance(data["success"], bool) else str(data["success"]).lower() in ("1", "true", "yes"),
            resource_cost=float(data.get("resource_cost", 0.0)),
            metadata=dict(meta),
        )


@dataclass
class EventStream:
    """Collection of calibrated events with summary checks."""

    records: list[EventRecord] = field(default_factory=list)

    def append(self, rec: EventRecord) -> None:
        self.records.append(rec)

    def extend(self, recs: Iterable[EventRecord]) -> None:
        self.records.extend(recs)

    def __len__(self) -> int:
        return len(self.records)

    def filter(
        self,
        *,
        run_id: str | None = None,
        condition: str | None = None,
        event_type: str | None = None,
        success: bool | None = None,
    ) -> list[EventRecord]:
        out = []
        for r in self.records:
            if run_id is not None and r.run_id != run_id:
                continue
            if condition is not None and r.condition != condition:
                continue
            if event_type is not None and r.event_type != event_type:
                continue
            if success is not None and r.success != success:
                continue
            out.append(r)
        return out

    def audit_failed_attempt_retention(self) -> dict[str, Any]:
        """Verify that failed attempts are explicitly retained alongside successes."""
        n_total = len(self.records)
        n_succ = sum(1 for r in self.records if r.success)
        n_fail = n_total - n_succ
        return {
            "n_events": n_total,
            "n_success": n_succ,
            "n_failure": n_fail,
            "failure_fraction": (n_fail / n_total) if n_total else 0.0,
            "retains_failures": n_fail > 0,
        }


def save_event_stream(records: Iterable[EventRecord], path: Path | str) -> Path:
    """Write ``EventRecord`` sequence to JSONL (``.jsonl``) or CSV (``.csv``)."""
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    recs = list(records)
    if out_path.suffix == ".csv":
        fieldnames = list(SCHEMA_FIELDS) + ["metadata_json"]
        with out_path.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=fieldnames)
            writer.writeheader()
            for r in recs:
                row = {k: getattr(r, k) for k in SCHEMA_FIELDS}
                row["metadata_json"] = json.dumps(r.metadata, sort_keys=True) if r.metadata else ""
                writer.writerow(row)
    else:
        with out_path.open("w", encoding="utf-8") as f:
            for r in recs:
                f.write(json.dumps(r.to_dict(), sort_keys=True) + "\n")
    return out_path


def load_event_stream(path: Path | str) -> EventStream:
    """Load ``EventStream`` from JSONL or CSV."""
    in_path = Path(path)
    records: list[EventRecord] = []
    if in_path.suffix == ".csv":
        with in_path.open("r", newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                row["metadata"] = row.pop("metadata_json", "")
                records.append(EventRecord.from_dict(row))
    else:
        with in_path.open("r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line:
                    records.append(EventRecord.from_dict(json.loads(line)))
    return EventStream(records=records)
