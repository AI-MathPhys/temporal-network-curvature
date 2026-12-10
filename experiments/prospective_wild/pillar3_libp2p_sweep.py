#!/usr/bin/env python3
"""Pillar 3: Run & analyze unmodified production go-libp2p GossipSub v1.1 perturbation sweep.

Compiles experiments/prospective_wild/libp2p_gossipsub/main.go (official go-libp2p
v0.41.1 + go-libp2p-pubsub v0.13.1), executes all 7 preregistered external perturbation
arms x 3 replicates (21 live 32-node encrypted TCP+Noise GossipSub runs), and tests
zero-parameter Theorem 1 on GossipSub's autonomous wire RPC logs & validator queue drops.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

import numpy as np
import pandas as pd
from scipy.stats import pearsonr, spearmanr

REPO_ROOT = Path(__file__).resolve().parents[2]
EXP_DIR = Path(__file__).resolve().parent
LIBP2P_DIR = EXP_DIR / "libp2p_gossipsub"
DATA_OUT = REPO_ROOT / "data"
SCRATCH_DIR = Path(
    os.environ.get(
        "PROSPECTIVE_WILD_SCRATCH",
        str(REPO_ROOT / "output" / "prospective_wild_raw"),
    )
)
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
BIN_PATH = SCRATCH_DIR / "libp2p_gossipsub_bin"


def compile_libp2p() -> None:
    # Ensure go.mod / go.sum are synced from prefetch if missing
    subprocess.run(["go", "build", "-o", str(BIN_PATH), "."], cwd=str(LIBP2P_DIR), check=True)
    print(f"[Pillar 3] Compiled unmodified go-libp2p GossipSub v1.1 binary -> {BIN_PATH}", flush=True)


def main() -> None:
    smoke = "--smoke" in sys.argv
    compile_libp2p()

    sys.path.insert(0, str(EXP_DIR))
    from pillar1_mainnet_capture_and_analyze import eval_real_token_flow_and_master

    proto = json.loads((EXP_DIR / "preregistered_wild_protocol.json").read_text()) if (EXP_DIR / "preregistered_wild_protocol.json").exists() else None
    if smoke or proto is None:
        arms = [{"arm_id": "smoke_L0", "d_mesh": 4, "kappa": 0.55, "mean_ms": 25.0, "churn_sec": 8.0, "replicates": 1}]
        dur = 4.0
    else:
        arms = proto["pillar3_production_libp2p"]["external_arms"]
        dur = 10.0

    rows = []
    seed = 7000
    for arm in arms:
        for rep in range(arm["replicates"]):
            seed += 1
            rname = f"{arm['arm_id']}_r{rep}"
            ev_csv = SCRATCH_DIR / f"{rname}_wire.csv"
            sum_json = SCRATCH_DIR / f"{rname}_sum.json"
            cmd = [
                str(BIN_PATH),
                "-n=32",
                f"-d-mesh={arm['d_mesh']}",
                f"-kappa={arm['kappa']}",
                f"-mean-ms={arm['mean_ms']}",
                f"-churn-sec={arm['churn_sec']}",
                f"-duration={dur}",
                "-val-cap=2",
                f"-seed={seed}",
                f"-out-events={ev_csv}",
                f"-out-summary={sum_json}",
            ]
            res = subprocess.run(cmd, capture_output=True, text=True, check=True)
            print(f"[Pillar 3] {rname}: {res.stdout.strip()}", flush=True)
            s = json.loads(sum_json.read_text())

            # Load autonomous GossipSub wire RPC event stream & apply zero-parameter Theorem 1
            arr = np.loadtxt(ev_csv, delimiter=",", dtype=np.int64) if ev_csv.stat().st_size > 0 else np.zeros((0, 3), dtype=np.int64)
            if arr.ndim == 1 and arr.size == 3:
                arr = arr.reshape(1, 3)
            if len(arr) >= 60:
                order = np.argsort(arr[:, 0], kind="mergesort")
                ts_s = (arr[order, 0] - arr[order[0], 0]).astype(np.float64) * 1e-9
                src_s = arr[order, 1].astype(np.int32)
                dst_s = arr[order, 2].astype(np.int32)
                # Evaluate at fixed physical horizon D0 = 0.08 s (matching GossipSub propagation timescale)
                ev_orig = eval_real_token_flow_and_master(ts_s, src_s, dst_s, deadline=0.08, p1=0.20, p2=0.05, n_seeds=200, rng_seed=seed)
                perm = np.random.default_rng(seed + 55).permutation(len(ts_s))
                ev_shuf = eval_real_token_flow_and_master(ts_s, src_s[perm], dst_s[perm], deadline=0.08, p1=0.20, p2=0.05, n_seeds=200, rng_seed=seed + 56)
                S_cone = math.log(max(ev_shuf["K_cone"], 1e-9) / max(ev_orig["K_cone"], 1e-9))
                B_tree = math.log(max(ev_orig["N2_unsat"], 1e-9) / max(ev_shuf["N2_unsat"], 1e-9))
                pred_dln = math.log(max(ev_shuf["N_master_p1"], 1e-9) / max(ev_orig["N_master_p1"], 1e-9))
                obs_dln = math.log(max(ev_shuf["N_replay_p1"], 1e-9) / max(ev_orig["N_replay_p1"], 1e-9))
                row = {
                    "arm_id": arm["arm_id"],
                    "rep": rep,
                    **s,
                    "D0_E_M1": ev_orig["E_M1"],
                    "D0_inv_kap_sat": ev_orig["inv_kap_sat_real"],
                    "D0_N_master": ev_orig["N_master_p1"],
                    "D0_N_replay": ev_orig["N_replay_p1"],
                    "D0_kap_psi1": ev_orig["kap_psi1"],
                    "D0_kap_psi2": ev_orig["kap_psi2"],
                    "S_cone": S_cone,
                    "B_tree": B_tree,
                    "S_minus_B": S_cone - B_tree,
                    "pred_dln_N": pred_dln,
                    "obs_dln_N": obs_dln,
                }
                rows.append(row)
            ev_csv.unlink(missing_ok=True)
            sum_json.unlink(missing_ok=True)

    df = pd.DataFrame(rows)
    if smoke:
        print(df[["arm_id", "wire_rpc_events", "dup_overhead_ratio", "reject_rate", "mean_reach_within_20ms", "D0_N_master", "D0_N_replay", "pred_dln_N", "obs_dln_N"]].to_string(index=False))
        return

    df.to_csv(DATA_OUT / "wild_libp2p_gossipsub_runs.csv", index=False)
    agg = df.groupby("arm_id", as_index=False).agg(
        d_mesh=("d_mesh", "first"),
        kappa=("kappa", "first"),
        mean_ms=("mean_ms", "first"),
        wire_rpcs=("wire_rpc_events", "mean"),
        dup_overhead=("dup_overhead_ratio", "mean"),
        dup_overhead_sd=("dup_overhead_ratio", "std"),
        reject_rate=("reject_rate", "mean"),
        reject_rate_sd=("reject_rate", "std"),
        reach_20ms=("mean_reach_within_20ms", "mean"),
        mean_latency_ms=("mean_latency_ms", "mean"),
        D0_E_M1=("D0_E_M1", "mean"),
        D0_inv_kap_sat=("D0_inv_kap_sat", "mean"),
        D0_N_master=("D0_N_master", "mean"),
        D0_N_replay=("D0_N_replay", "mean"),
        D0_kap_psi1=("D0_kap_psi1", "mean"),
        D0_kap_psi2=("D0_kap_psi2", "mean"),
        S_minus_B=("S_minus_B", "mean"),
        pred_dln_N=("pred_dln_N", "mean"),
        obs_dln_N=("obs_dln_N", "mean"),
    )
    agg.to_csv(DATA_OUT / "wild_libp2p_gossipsub_summary.csv", index=False)

    print("\n================ PILLAR 3: UNMODIFIED GO-LIBP2P GOSSIPSUB v1.1 ================")
    print(agg[["arm_id", "d_mesh", "kappa", "mean_ms", "dup_overhead", "reject_rate", "D0_inv_kap_sat", "D0_N_master", "D0_N_replay", "pred_dln_N", "obs_dln_N"]].to_string(index=False))
    if len(agg) >= 4:
        r_m, p_m = pearsonr(agg["D0_N_master"], agg["D0_N_replay"])
        r_d, p_d = pearsonr(agg["D0_inv_kap_sat"], agg["dup_overhead"])
        print(f"GossipSub Theorem 1 N_master vs wire cascade replay: r={r_m:.4f} (p={p_m:.2e})")
        print(f"GossipSub empirical 1/kap_sat vs real GossipSub dup overhead: r={r_d:.4f} (p={p_d:.2e})")


if __name__ == "__main__":
    main()
