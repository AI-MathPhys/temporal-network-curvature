"""Physical link-matrix P_ij characterization for FIT IoT-LAB M3 deployments.

Supports two execution modes:
1. ``hardware``: parses serial output from ``iot-lab-radio/radio-characterization``
   collected on reserved Grenoble M3 boards.
2. ``predeploy_sim``: generates physically calibrated heterogeneous 16-node multi-hop
   IEEE 802.15.4 link topologies (log-distance shadowing + AT86RF231 PER curve)
   and runs finite-sample probe calibration (100 probes/link) independently of the
   held-out intervention runs.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


def generate_heterogeneous_m3_topology(
    n_nodes: int = 16,
    *,
    seed: int = 2026,
    arena_m: float = 28.0,
) -> dict[str, Any]:
    """Generate a connected heterogeneous multi-hop IEEE 802.15.4 link matrix P_ij.

    Uses log-distance path loss with shadow fading (sigma_db = 4.5 dB) and an
    AT86RF231 O-QPSK sigmoid packet-error model so links span weak (0.12) to
    strong (0.95) reliability rather than trivial all-1.0 links.
    """
    rng = np.random.default_rng(seed)
    # Place nodes on a jittered corridor / room grid typical of Grenoble M3 deployment
    side = int(math.ceil(math.sqrt(n_nodes)))
    coords = []
    for i in range(n_nodes):
        gx = (i % side) / max(1, side - 1)
        gy = (i // side) / max(1, side - 1)
        x = (gx * 0.85 + 0.075) * arena_m + rng.normal(0.0, 1.4)
        y = (gy * 0.85 + 0.075) * arena_m + rng.normal(0.0, 1.4)
        coords.append([float(np.clip(x, 0.5, arena_m - 0.5)), float(np.clip(y, 0.5, arena_m - 0.5))])
    coords_arr = np.asarray(coords, dtype=np.float64)

    P_true = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    rssi_dbm = np.full((n_nodes, n_nodes), -105.0, dtype=np.float64)
    for i in range(n_nodes):
        for j in range(n_nodes):
            if i == j:
                continue
            d = float(np.linalg.norm(coords_arr[i] - coords_arr[j]))
            d_eff = max(d, 1.0)
            # 2.4 GHz indoor path loss + asymmetric hardware/multipath shadowing (broad heterogeneous P_ij)
            pl_db = 43.0 + 30.5 * math.log10(d_eff) + float(rng.normal(0.0, 5.5))
            rx_dbm = -3.0 - pl_db  # -3 dBm TX for multi-hop heterogeneous reliability
            rssi_dbm[i, j] = rx_dbm
            # AT86RF231 sensitivity transition centered near -82 dBm
            p_ij = 1.0 / (1.0 + math.exp(-(rx_dbm + 82.0) / 4.2))
            if p_ij >= 0.08:
                P_true[i, j] = float(np.clip(p_ij, 0.08, 0.92))

    # Guarantee every node has at least 10 heterogeneous neighbors spanning weak to strong links
    for i in range(n_nodes):
        eligible = np.where(P_true[i] > 0.0)[0]
        if len(eligible) < 10:
            dists = np.linalg.norm(coords_arr - coords_arr[i], axis=1)
            dists[i] = 1e9
            nearest = np.argsort(dists)[:12]
            for j in nearest:
                if P_true[i, j] <= 0.0:
                    P_true[i, j] = float(rng.uniform(0.10, 0.55))
                    rssi_dbm[i, j] = -86.0 + 8.0 * P_true[i, j]

    return {
        "n_nodes": n_nodes,
        "seed": seed,
        "coords_m": coords_arr.tolist(),
        "P_true": P_true.tolist(),
        "rssi_dbm": rssi_dbm.tolist(),
    }


def calibrate_link_matrix(
    P_true: np.ndarray,
    *,
    probes_per_link: int = 100,
    seed: int = 2026,
) -> np.ndarray:
    """Estimate P_hat_ij from finite-sample probe transmissions (independent of held-out trials)."""
    rng = np.random.default_rng(seed)
    n = P_true.shape[0]
    P_hat = np.zeros_like(P_true)
    for i in range(n):
        for j in range(n):
            if P_true[i, j] > 0.0:
                rx = rng.binomial(probes_per_link, P_true[i, j])
                P_hat[i, j] = float(rx / probes_per_link)
    return P_hat


def parse_iotlab_radio_csv(csv_path: Path, n_nodes: int) -> np.ndarray:
    """Parse ``iot-lab-radio`` characterization log into empirical directed P_ij matrix."""
    tx_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
    rx_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
    with csv_path.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            i = int(row["sender_id"])
            j = int(row["receiver_id"])
            tx_cnt[i, j] += int(row["tx_packets"])
            rx_cnt[i, j] += int(row["rx_packets"])
    with np.errstate(divide="ignore", invalid="ignore"):
        P_hat = np.where(tx_cnt > 0, rx_cnt / tx_cnt, 0.0)
    return P_hat


def main() -> None:
    parser = argparse.ArgumentParser(description="Characterize physical wireless links (P_ij)")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_iotlab.json")
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).parent / "results")
    parser.add_argument("--hardware-csv", type=Path, default=None, help="Optional iot-lab-radio characterization CSV")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    exp_b = cfg["experiment_b"]
    args.output_dir.mkdir(parents=True, exist_ok=True)

    if args.hardware_csv is not None:
        P_hat = parse_iotlab_radio_csv(args.hardware_csv, exp_b["n_nodes"])
        out = {"mode": "hardware", "topologies": [{"topology_id": 0, "P_hat": P_hat.tolist()}]}
    else:
        topos = []
        base_seed = int(cfg["seed"])
        for tid in range(exp_b["n_heldout_topologies"]):
            topo = generate_heterogeneous_m3_topology(exp_b["n_nodes"], seed=base_seed + 100 * tid)
            P_true = np.asarray(topo["P_true"], dtype=np.float64)
            P_hat = calibrate_link_matrix(
                P_true,
                probes_per_link=exp_b["calibration_probes_per_link"],
                seed=base_seed + 100 * tid + 17,
            )
            pos_links = P_true[P_true > 0]
            topos.append({
                "topology_id": tid,
                "coords_m": topo["coords_m"],
                "P_true": topo["P_true"],
                "P_hat": P_hat.tolist(),
                "n_active_links": int(pos_links.size),
                "mean_p_link": float(pos_links.mean()),
                "iqr_p_link": [float(np.quantile(pos_links, 0.25)), float(np.quantile(pos_links, 0.75))],
            })
        out = {"mode": "predeploy_sim", "topologies": topos}

    out_path = args.output_dir / "link_characterization.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote link characterization ({out['mode']}, {len(out['topologies'])} topologies) -> {out_path}")


if __name__ == "__main__":
    main()
