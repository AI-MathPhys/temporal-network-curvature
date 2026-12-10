#!/usr/bin/env python3
"""Unattended 24-hour diurnal prospective capture daemon (24 x 1-hour epochs).

Streams live post-anchor Ethereum WebSocket mempool + blocks, post-anchor
Ethereum/Polygon/Base ERC-20 transfers, RIPE RIS BGP, Bluesky Jetstream human
attention queues, and Wikimedia SSE across 24 consecutive 1-hour epochs,
flushing cumulative hourly summary CSVs into data/diurnal_24h/ after every hour.
"""

from __future__ import annotations

from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import sys
import threading
import time

import numpy as np
import pandas as pd

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parents[1]
OUT_DIR = REPO_ROOT / "data" / "diurnal_24h"
OUT_DIR.mkdir(parents=True, exist_ok=True)
SCRATCH_24H = Path(
    str(REPO_ROOT / "output" / "diurnal_24h_logs")
)
SCRATCH_24H.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, str(EXP_DIR))
from lock_preregistration import get_btc_anchor, get_evm_anchor
from pillar1_mainnet_capture_and_analyze import (
    capture_live_eth_mempool_and_blocks,
    compute_mean_node_iet,
    eval_real_token_flow_and_master,
    fetch_post_anchor_erc20_transfers,
)
from pillar2_wild_streams_capture_and_analyze import (
    analyze_bgp,
    analyze_bluesky,
    analyze_wikimedia,
    capture_bluesky,
    capture_ripe_bgp,
    capture_wikimedia,
)


def main() -> None:
    base_proto = json.loads((EXP_DIR / "preregistered_wild_protocol.json").read_text())
    chains = base_proto["pillar1_chains_and_tokens"]

    start_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    cur_anchors = {
        "ethereum": get_evm_anchor(chains["ethereum"]["rpc_http"]),
        "polygon": get_evm_anchor(chains["polygon"]["rpc_http"]),
        "base": get_evm_anchor(chains["base"]["rpc_http"]),
        "bitcoin": get_btc_anchor(),
    }
    meta_path = OUT_DIR / "diurnal_24h_anchor_and_status.json"
    status = {
        "started_utc": start_utc,
        "initial_anchors": cur_anchors,
        "target_epochs": 24,
        "epoch_duration_sec": 3600,
        "completed_epochs": 0,
        "last_updated_utc": start_utc,
    }
    meta_path.write_text(json.dumps(status, indent=2) + "\n")

    eth_blk_accum = []
    hourly_tok_accum = []
    wild_epoch_accum = []
    bsky_queue_accum = []

    for ep in range(24):
        ep_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        print(f"[24h Diurnal] Starting hour {ep+1}/24 at {ep_utc}...", flush=True)

        bgp_l, bsky_l, wiki_l = [], [], []
        eth_res_box: dict = {}

        def run_eth_ep() -> None:
            try:
                p_seen, blks, p_arr = capture_live_eth_mempool_and_blocks(
                    cur_anchors["ethereum"]["block_number"], 3540.0, chains["ethereum"]["rpc_http"]
                )
                eth_res_box["p_seen"] = p_seen
                eth_res_box["blks"] = blks
                eth_res_box["p_arr"] = p_arr
            except Exception as e:
                print(f"[24h Diurnal] ETH hour {ep+1} err: {e}", flush=True)

        t_eth = threading.Thread(target=run_eth_ep, daemon=True)
        t_bgp = threading.Thread(target=capture_ripe_bgp, args=(3540.0, bgp_l, 350000), daemon=True)
        t_bsk = threading.Thread(target=capture_bluesky, args=(3540.0, bsky_l, 350000), daemon=True)
        t_wik = threading.Thread(target=capture_wikimedia, args=(3540.0, wiki_l, 150000), daemon=True)
        for t in (t_eth, t_bgp, t_bsk, t_wik):
            t.start()
        for t in (t_eth, t_bgp, t_bsk, t_wik):
            t.join()

        # Process ETH blocks for this hour
        blks = eth_res_box.get("blks", [])
        p_seen = eth_res_box.get("p_seen", {})
        p_arr = eth_res_box.get("p_arr", [])
        if blks:
            arr_np = np.array([a[0] for a in p_arr], dtype=np.float64) if p_arr else np.zeros(0)
            for idx_b, b in enumerate(blks):
                bts = float(b["block_ts"])
                prev_ts = float(blks[idx_b - 1]["block_ts"]) if idx_b > 0 else bts - 12.0
                s_arr = arr_np[(arr_np >= prev_ts) & (arr_np < bts)] if len(arr_np) else np.zeros(0)
                if len(s_arr) >= 6:
                    dts = np.diff(s_arr)
                    ms, sds = float(np.mean(dts)), float(np.std(dts))
                    arr_B = (sds - ms) / max(sds + ms, 1e-9)
                else:
                    arr_B = np.nan
                waits = [max(0.0, bts - p_seen[tx["hash"]]) for tx in b["txs"] if tx["hash"] in p_seen and -2.0 <= bts - p_seen[tx["hash"]] <= 600.0]
                eth_blk_accum.append({
                    "epoch": ep, "block_number": b["block_number"], "block_ts": b["block_ts"],
                    "tx_count": len(b["txs"]), "gas_util": b["gas_used"] / max(b["gas_limit"], 1),
                    "base_fee_gwei": b["base_fee_gwei"], "slot_arrival_burstiness_B": arr_B,
                    "n_matched": len(waits),
                    "median_wait_sec": float(np.median(waits)) if waits else np.nan,
                    "overflow_gt_12s_rate": float(np.mean(np.array(waits) > 12.0)) if waits else np.nan,
                })
            pd.DataFrame(eth_blk_accum).to_csv(OUT_DIR / "diurnal_eth_mempool_blocks.csv", index=False)

        # Fetch hourly post-anchor ERC-20 transfers & advance anchors for next hour
        for cname, ccfg in chains.items():
            try:
                anc = cur_anchors[cname]
                tip_end, streams = fetch_post_anchor_erc20_transfers(
                    cname, ccfg["rpc_http"], anc["block_number"], anc["block_timestamp_utc"], ccfg["nominal_block_sec"], ccfg["tokens"]
                )
                cur_anchors[cname] = get_evm_anchor(ccfg["rpc_http"])
                for sym, (ts_a, s_a, d_a) in streams.items():
                    if len(ts_a) >= 200:
                        mu_s = compute_mean_node_iet(ts_a, s_a)
                        D_ev = float(np.clip(10.0 * mu_s, 15.0, 120.0))
                        ev = eval_real_token_flow_and_master(ts_a, s_a, d_a, D_ev, n_seeds=180, rng_seed=1000 + ep)
                        hourly_tok_accum.append({
                            "epoch": ep, "epoch_utc": ep_utc, "token": sym, "chain": cname,
                            "n_transfers": int(len(ts_a)), "D_eval_sec": D_ev,
                            "E_M1": ev["E_M1"], "real_flow_reach": ev["real_flow_reach"],
                            "N_master_det": ev["N_master_det"], "inv_kap_sat": ev["inv_kap_sat_real"],
                            "kap_psi1": ev["kap_psi1"], "kap_psi2": ev["kap_psi2"],
                        })
            except Exception as e:
                print(f"[24h Diurnal] {cname} ERC20 hour {ep+1} err: {e}", flush=True)
        if hourly_tok_accum:
            pd.DataFrame(hourly_tok_accum).to_csv(OUT_DIR / "diurnal_hourly_tokens.csv", index=False)

        # Process BGP, Bluesky, and Wikimedia for this hour
        for fn, lst, tag in [(analyze_bgp, bgp_l, "bgp"), (analyze_bluesky, bsky_l, "bsky"), (analyze_wikimedia, wiki_l, "wiki")]:
            if len(lst) >= 200:
                try:
                    r = fn(lst)
                    r.pop("rg_rows", None)
                    r.pop("inv_row", None)
                    r["epoch"] = ep
                    r["epoch_utc"] = ep_utc
                    wild_epoch_accum.append(r)
                except Exception as e:
                    print(f"[24h Diurnal] {tag} hour {ep+1} analyze err: {e}", flush=True)
        if wild_epoch_accum:
            pd.DataFrame(wild_epoch_accum).to_csv(OUT_DIR / "diurnal_wild_streams_hourly.csv", index=False)

        status["completed_epochs"] = ep + 1
        status["last_updated_utc"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        meta_path.write_text(json.dumps(status, indent=2) + "\n")
        print(f"[24h Diurnal] Completed hour {ep+1}/24 cleanly.", flush=True)


if __name__ == "__main__":
    main()
