"""Offline preparation only: creates plans, never allocates or executes trials."""

from __future__ import annotations

import random


def make_plan(cfg: dict) -> list[dict]:
    if cfg["execution_mode"] not in ("fabric_live", "digitalocean_live"):
        raise ValueError("Expected a dedicated live configuration")
    if cfg["artificial_wan_delay_ms"] or cfg["artificial_wan_jitter_ms"]:
        raise ValueError("Primary live trials cannot use artificial WAN delays")
    duration_ms = cfg["measurement_seconds"] * 1000
    period_ms = cfg["publisher_period_ms"]
    if period_ms <= 0 or duration_ms <= 0 or duration_ms % period_ms:
        raise ValueError(
            "Measurement duration must be a positive integral number of periods"
        )
    count = int(duration_ms // period_ms)
    rows = []
    for stage_idx, (stage, spec) in enumerate(cfg["stages"].items()):
        if spec["peers"] < cfg["n_publishers"]:
            raise ValueError("Publishers cannot exceed peers")
        if stage in ("F0", "F1") and "curvature_guided" in spec["schedules"]:
            raise ValueError("Calibration cannot contain the optimized intervention")
        # Seed namespaces are disjoint by stage; topology stays matched across
        # policies and capacities for a replicate. Statistical resampling must
        # retain this dependence across capacity-specific blocks.
        for rep in range(spec["repeats"]):
            topology_seed = cfg["seed"] + stage_idx * 100_000 + rep
            capacities = list(spec["capacities"])
            random.Random(topology_seed + 20_000).shuffle(capacities)
            for capacity in capacities:
                block = f"{stage}_r{rep:02d}_k{capacity}"
                policies = list(spec["schedules"])
                random.Random(topology_seed + 30_000 + capacity).shuffle(policies)
                for policy in policies:
                    rows.append(
                        {
                            "order": len(rows) + 1,
                            "run_id": f"{block}_{policy}",
                            "block_id": block,
                            "stage": stage,
                            "role": spec["role"],
                            "replicate": rep,
                            "topology_seed": topology_seed,
                            "schedule_seed": topology_seed + 40_000,
                            "n_nodes": spec["peers"],
                            "n_publishers": cfg["n_publishers"],
                            "mesh_degree": spec["mesh_degree"],
                            "val_cap": capacity,
                            "schedule": policy,
                            "measurement_seconds": cfg["measurement_seconds"],
                            "messages_per_publisher": count,
                            "scheduled_messages": count * cfg["n_publishers"],
                            "requires_prediction_lock": stage not in ("F0", "F1"),
                            "site_pair": "|".join(cfg["sites"])
                            if stage != "F5"
                            else "|".join(
                                cfg.get("geographical_transfer_sites") or ["UNRESOLVED"]
                            ),
                            "execution_mode": cfg["execution_mode"],
                            "status": "planned_not_executed",
                        }
                    )
    return rows
