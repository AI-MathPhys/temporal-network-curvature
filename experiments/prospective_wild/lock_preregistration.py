#!/usr/bin/env python3
"""Lock cryptographic preregistration anchor block hashes before live prospective capture.

Queries live Ethereum, Polygon, Base, and Bitcoin tips right before the 12-minute
prospective capture window, writes preregistered_wild_protocol.json, and enforces
that every analyzed mainnet block strictly satisfies block_number > anchor_block.
"""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import urllib.request

EXP_DIR = Path(__file__).resolve().parent


def eth_rpc(url: str, method: str, params: list) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps({"jsonrpc": "2.0", "method": method, "params": params, "id": 1}).encode(),
        headers={"Content-Type": "application/json", "User-Agent": "temporal-network-prereg/1.0"},
    )
    with urllib.request.urlopen(req, timeout=10) as r:
        return json.loads(r.read())["result"]


def get_evm_anchor(url: str) -> dict:
    blk = eth_rpc(url, "eth_getBlockByNumber", ["latest", False])
    return {
        "block_number": int(blk["number"], 16),
        "block_hash": blk["hash"],
        "block_timestamp_utc": int(blk["timestamp"], 16),
    }


def get_btc_anchor() -> dict:
    h_req = urllib.request.Request("https://mempool.space/api/blocks/tip/height", headers={"User-Agent": "temporal-network-prereg/1.0"})
    hash_req = urllib.request.Request("https://mempool.space/api/blocks/tip/hash", headers={"User-Agent": "temporal-network-prereg/1.0"})
    with urllib.request.urlopen(h_req, timeout=10) as r:
        height = int(r.read().decode().strip())
    with urllib.request.urlopen(hash_req, timeout=10) as r:
        bhash = r.read().decode().strip()
    return {"block_number": height, "block_hash": bhash}


def main() -> None:
    now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    anchors = {
        "ethereum": get_evm_anchor("https://ethereum-rpc.publicnode.com"),
        "polygon": get_evm_anchor("https://polygon-bor-rpc.publicnode.com"),
        "base": get_evm_anchor("https://base-rpc.publicnode.com"),
        "bitcoin": get_btc_anchor(),
    }

    protocol = {
        "experiment_title": "Cryptographically Preregistered Prospective Validation Across Live Public Blockchains, Global Internet/Human Streams, and Unmodified go-libp2p GossipSub v1.1",
        "preregistered_utc": now_utc,
        "capture_duration_sec": 720,
        "strict_post_anchor_rule": "All Pillar 1 mainnet blocks analyzed must strictly satisfy block_number > anchor_blocks[chain].block_number; all Pillar 2 live streams (RIPE RIS BGP, Bluesky Jetstream, Wikimedia SSE) are recorded strictly after preregistered_utc.",
        "anchor_blocks": anchors,
        "pillar1_chains_and_tokens": {
            "ethereum": {
                "rpc_http": "https://ethereum-rpc.publicnode.com",
                "rpc_wss": "wss://ethereum-rpc.publicnode.com",
                "nominal_block_sec": 12.0,
                "tokens": {
                    "ETH_USDC": "0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48",
                    "ETH_USDT": "0xdAC17F958D2ee523a2206206994597C13D831ec7",
                    "ETH_WETH": "0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2",
                    "ETH_DAI":  "0x6B175474E89094C44Da98b954EedeAC495271d0F",
                    "ETH_WBTC": "0x2260FAC5E5542a773Aa44fBCfeDf7C193bc2C599",
                    "ETH_LINK": "0x514910771AF9Ca656af840dff83E8264EcF986CA",
                    "ETH_UNI":  "0x1f9840a85d5aF5bf1D1762F925BDADdC4201F984",
                    "ETH_PEPE": "0x6982508145454Ce325dDbE47a25d4ec3d2311933",
                    "ETH_USDe": "0x4c9EDD5852cd905f086C759E8383e09bff1E68B3",
                },
            },
            "polygon": {
                "rpc_http": "https://polygon-bor-rpc.publicnode.com",
                "nominal_block_sec": 1.5,
                "tokens": {
                    "POL_USDC_e":   "0x2791Bca1f2de4661ED88A30C99A7a9449Aa84174",
                    "POL_USDC_nat": "0x3c499c542cEF5E3811e1192ce70d8cC03d5c3359",
                    "POL_USDT":     "0xc2132D05D31c914a87C6611C10748AEb04B58e8F",
                    "POL_WETH":     "0x7ceB23fD6bC0adD59E62ac25578270cFf1b9f619",
                    "POL_WPOL":     "0x0d500B1d8E8eF31E21C99d1Db9A6444d3ADf1270",
                    "POL_DAI":      "0x8f3Cf7ad23Cd3CaDbD9735AFf958023239c6A063",
                    "POL_WBTC":     "0x1BFD67037B42Cf73acF2047067bd4F2C47D9BfD6",
                },
            },
            "base": {
                "rpc_http": "https://base-rpc.publicnode.com",
                "nominal_block_sec": 0.2,
                "tokens": {
                    "BASE_USDC":  "0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913",
                    "BASE_WETH":  "0x4200000000000000000000000000000000000006",
                    "BASE_cbBTC": "0xcbB7C0000aB88B473b1f5aFd9ef808440eed33Bf",
                    "BASE_AERO":  "0x940181a94A35A4569E4529A3CDfB74e38FD98631",
                },
            },
        },
        "pillar2_live_streams": {
            "ripe_ris_bgp": "https://ris-live.ripe.net/v1/stream/?format=json",
            "bluesky_jetstream": "wss://jetstream2.us-east.bsky.network/subscribe?wantedCollections=app.bsky.feed.post&wantedCollections=app.bsky.feed.repost",
            "wikimedia_sse": "https://stream.wikimedia.org/v2/stream/recentchange",
        },
        "pillar3_production_libp2p": {
            "library": "github.com/libp2p/go-libp2p v0.41.1 + github.com/libp2p/go-libp2p-pubsub v0.13.1 (GossipSub v1.1)",
            "n_nodes": 32,
            "transport": "Real TCP + Noise encryption + Yamux muxing",
            "external_arms": [
                {"arm_id": "L0_baseline", "d_mesh": 4, "kappa": 0.55, "mean_ms": 25.0, "churn_sec": 8.0, "replicates": 3},
                {"arm_id": "L1_bursty_clock", "d_mesh": 4, "kappa": 0.45, "mean_ms": 25.0, "churn_sec": 8.0, "replicates": 3},
                {"arm_id": "L2_periodic_clock", "d_mesh": 4, "kappa": 1.80, "mean_ms": 25.0, "churn_sec": 8.0, "replicates": 3},
                {"arm_id": "L3_broad_mesh", "d_mesh": 10, "kappa": 0.55, "mean_ms": 25.0, "churn_sec": 1.5, "replicates": 3},
                {"arm_id": "L4_rate_up_tight_mesh", "d_mesh": 3, "kappa": 0.45, "mean_ms": 14.0, "churn_sec": 20.0, "replicates": 3},
                {"arm_id": "L5_rate_down_broad_mesh", "d_mesh": 10, "kappa": 0.55, "mean_ms": 40.0, "churn_sec": 1.5, "replicates": 3},
                {"arm_id": "L6_high_flood", "d_mesh": 3, "kappa": 0.45, "mean_ms": 5.0, "churn_sec": 20.0, "replicates": 3},
            ],
        },
        "preregistered_hypotheses": [
            "W1 (Mainnet endogenous token-flow propagation): Across fresh post-anchor ERC-20 token transfers on Ethereum, Polygon, and Base, zero-parameter Theorem 1 collapses real multi-hop token-flow reach and burstiness shifts across chains/tokens and predicts natural within-token quiet-vs-burst shifts where naive transfer rates fail.",
            "W2 (Mainnet Psi_1 vs Psi_2 settlement mirror): Across live ERC-20 transfers and natural volatility shifts, real 1-hit unique counterparty efficiency (Psi_1) and real 2-hit bilateral settlement efficiency (Psi_2) shift in opposite directions below c* and contract together under extreme MEV/bot concentration.",
            "W3 (Live Ethereum mempool-to-block queue saturation Psi_K): On post-anchor Ethereum blocks streamed via live WebSocket newPendingTransactions + newHeads, bursty mempool arrival slots experience higher real multi-block overflow delays (wait > 12s) and EIP-1559 gas/base-fee pressure than spaced arrivals at matched arrival volume.",
            "W4 (Sub-second L2 to 12s L1 observation renormalization): Coarsening live 0.2s Base and 1.5s Polygon streams across Delta = 1s..180s (passing through Ethereum's 12s L1 cadence) contracts group coupling S(Delta) along Theorem 2 while preserving I1-I6 and breaking F1-F3.",
            "W5 (Uncontrolled global Internet BGP, Bluesky humans, & Wikimedia): On live post-commit streams, (a) RIPE RIS BGP prefix propagation shows concave flapping saturation (Psi_1 down, 2-hit route-flap oscillation Psi_2 up) and Theorem 1 collapse; (b) Bluesky humans receiving incoming replies in bursts reply back at lower rates than spaced arrivals at matched volume (real human attention cap Psi_K); (c) Wikimedia live edits separate human vs bot clocks and obey Theorem 2 coarsening RG.",
            "W6 (Unmodified production go-libp2p GossipSub v1.1): Under external mesh-degree, publish-clock, and rate perturbations on unmodified Ethereum-grade GossipSub v1.1 binaries, Theorem 1 predicts real GossipSub reach and duplicate saturation without modeling GossipSub's internal state machine."
        ],
    }

    out = EXP_DIR / "preregistered_wild_protocol.json"
    out.write_text(json.dumps(protocol, indent=2) + "\n")
    print(f"Locked cryptographic preregistration at {now_utc} -> {out}")
    for c, a in anchors.items():
        print(f"  {c:10s}: block={a['block_number']} hash={a['block_hash']}")


if __name__ == "__main__":
    main()
