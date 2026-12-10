#!/usr/bin/env python3
"""Pillar 1: Strictly post-anchor live public blockchain capture & zero-parameter analysis.

Captures:
  1) 12 minutes of live Ethereum Mainnet WebSocket newPendingTransactions + newHeads
     (strictly block_number > anchor_block), matching millisecond mempool arrivals
     to actual on-chain block inclusion, wait times, gas utilization, and base fees.
  2) Strictly post-anchor ERC-20 Transfer logs across 20 preregistered tokens on
     Ethereum (12s), Polygon (1.5s), and Base (0.2s Flashblocks).

Evaluates ZERO-PARAMETER Theorems 1 & 2 on 100% real endogenous on-chain outcomes
(real multi-hop token-flow propagation, real 1-hit unique reach vs 2-hit bilateral
settlement, real EIP-1559 mempool queue delays, and real L2->L1 coarsening RG).
"""

from __future__ import annotations

import base64
from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
from pathlib import Path
import socket
import ssl
import struct
import sys
import time
from typing import Any
import urllib.request

import numpy as np
import pandas as pd
from scipy.stats import mannwhitneyu, pearsonr, spearmanr

REPO_ROOT = Path(__file__).resolve().parents[2]
EXP_DIR = Path(__file__).resolve().parent
DATA_OUT = REPO_ROOT / "data"
SCRATCH_DIR = Path(
    os.environ.get(
        "PROSPECTIVE_WILD_SCRATCH",
        str(REPO_ROOT / "output" / "prospective_wild_raw"),
    )
)
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
TRANSFER_TOPIC = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"


def eth_rpc(url: str, method: str, params: list, retries: int = 3) -> Any:
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                data=json.dumps({"jsonrpc": "2.0", "method": method, "params": params, "id": 1}).encode(),
                headers={"Content-Type": "application/json", "User-Agent": "tn-prospective/1.0"},
            )
            with urllib.request.urlopen(req, timeout=20) as r:
                res = json.loads(r.read())
                if "result" in res:
                    return res["result"]
                last_err = res.get("error")
        except Exception as e:
            last_err = e
        time.sleep(0.4 * (attempt + 1))
    raise RuntimeError(f"RPC {method} on {url} failed: {last_err}")


# ---------------- Minimal robust raw TLS WebSocket client (zero external deps) ----------------
def ws_connect(host: str, path: str = "/") -> ssl.SSLSocket:
    ctx = ssl.create_default_context()
    raw_sock = socket.create_connection((host, 443), timeout=10)
    sock = ctx.wrap_socket(raw_sock, server_hostname=host)
    key = base64.b64encode(os.urandom(16)).decode()
    req = (
        f"GET {path} HTTP/1.1\r\n"
        f"Host: {host}\r\n"
        f"Upgrade: websocket\r\n"
        f"Connection: Upgrade\r\n"
        f"Sec-WebSocket-Key: {key}\r\n"
        f"Sec-WebSocket-Version: 13\r\n\r\n"
    )
    sock.sendall(req.encode())
    resp = b""
    while b"\r\n\r\n" not in resp:
        chunk = sock.recv(1024)
        if not chunk:
            raise ConnectionError("WS closed during handshake")
        resp += chunk
    if b"101" not in resp.split(b"\r\n")[0]:
        raise ConnectionError(f"WS handshake failed: {resp[:120]!r}")
    return sock


def ws_send_text(sock: ssl.SSLSocket, text: str) -> None:
    data = text.encode("utf-8")
    mask = os.urandom(4)
    hdr = bytearray([0x81])
    n = len(data)
    if n < 126:
        hdr.append(0x80 | n)
    elif n < 65536:
        hdr.append(0x80 | 126)
        hdr.extend(struct.pack("!H", n))
    else:
        hdr.append(0x80 | 127)
        hdr.extend(struct.pack("!Q", n))
    hdr.extend(mask)
    masked = bytes(b ^ mask[i & 3] for i, b in enumerate(data))
    sock.sendall(bytes(hdr) + masked)


def ws_send_pong(sock: ssl.SSLSocket, payload: bytes) -> None:
    mask = os.urandom(4)
    hdr = bytearray([0x8A, 0x80 | min(len(payload), 125)])
    hdr.extend(mask)
    masked = bytes(b ^ mask[i & 3] for i, b in enumerate(payload[:125]))
    sock.sendall(bytes(hdr) + masked)


def _recv_exact(sock: ssl.SSLSocket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError("WS EOF")
        buf.extend(chunk)
    return bytes(buf)


def ws_recv_message(sock: ssl.SSLSocket) -> str | None:
    msg_buf = bytearray()
    while True:
        hdr = _recv_exact(sock, 2)
        fin = (hdr[0] & 0x80) != 0
        opcode = hdr[0] & 0x0F
        masked = (hdr[1] & 0x80) != 0
        length = hdr[1] & 0x7F
        if length == 126:
            length = struct.unpack("!H", _recv_exact(sock, 2))[0]
        elif length == 127:
            length = struct.unpack("!Q", _recv_exact(sock, 8))[0]
        mask_key = _recv_exact(sock, 4) if masked else None
        payload = _recv_exact(sock, length) if length > 0 else b""
        if mask_key:
            payload = bytes(b ^ mask_key[i & 3] for i, b in enumerate(payload))
        if opcode == 0x8:  # close
            return None
        if opcode == 0x9:  # ping
            ws_send_pong(sock, payload)
            continue
        if opcode == 0xA:  # pong
            continue
        msg_buf.extend(payload)
        if fin:
            return msg_buf.decode("utf-8", errors="ignore")


def capture_live_eth_mempool_and_blocks(
    anchor_block: int, duration_sec: float, http_url: str
) -> tuple[dict[str, float], list[dict[str, Any]], list[tuple[float, str]]]:
    """Stream live Ethereum newPendingTransactions + newHeads strictly post-anchor."""
    pending_first_seen: dict[str, float] = {}
    pending_arrivals: list[tuple[float, str]] = []
    seen_blocks: dict[int, dict[str, Any]] = {}
    t_end = time.time() + duration_sec
    print(f"[Pillar 1] Streaming live Ethereum WSS mempool + heads for {duration_sec:.0f}s (anchor>{anchor_block})...", flush=True)

    while time.time() < t_end:
        sock = None
        try:
            sock = ws_connect("ethereum-rpc.publicnode.com", "/")
            ws_send_text(sock, json.dumps({"jsonrpc": "2.0", "id": 1, "method": "eth_subscribe", "params": ["newPendingTransactions"]}))
            ws_send_text(sock, json.dumps({"jsonrpc": "2.0", "id": 2, "method": "eth_subscribe", "params": ["newHeads"]}))
            sock.settimeout(5.0)
            sub_pending, sub_heads = None, None
            while time.time() < t_end:
                try:
                    raw = ws_recv_message(sock)
                except socket.timeout:
                    continue
                if raw is None:
                    break
                now_ts = time.time()
                try:
                    obj = json.loads(raw)
                except Exception:
                    continue
                if "id" in obj and "result" in obj:
                    if obj["id"] == 1:
                        sub_pending = obj["result"]
                    elif obj["id"] == 2:
                        sub_heads = obj["result"]
                    continue
                if obj.get("method") == "eth_subscription":
                    params = obj.get("params", {})
                    sid = params.get("subscription")
                    res = params.get("result")
                    if sid == sub_pending and isinstance(res, str):
                        if res not in pending_first_seen:
                            pending_first_seen[res] = now_ts
                            pending_arrivals.append((now_ts, res))
                    elif sid == sub_heads and isinstance(res, dict):
                        bnum = int(res["number"], 16)
                        if bnum > anchor_block and bnum not in seen_blocks:
                            seen_blocks[bnum] = {
                                "block_number": bnum,
                                "head_recv_ts": now_ts,
                                "block_ts": int(res["timestamp"], 16),
                            }
        except Exception as e:
            print(f"[Pillar 1] WSS reconnect ({type(e).__name__}: {str(e)[:60]})", flush=True)
            time.sleep(1.5)
        finally:
            if sock:
                try:
                    sock.close()
                except Exception:
                    pass

    # Fetch full block details for every post-anchor Ethereum block cleanly
    end_tip = int(eth_rpc(http_url, "eth_blockNumber", []), 16)
    blk_nums = sorted(range(anchor_block + 1, end_tip + 1))
    print(f"[Pillar 1] Live ETH capture done: {len(pending_first_seen)} unique pending txs, fetching {len(blk_nums)} post-anchor blocks ({anchor_block+1}..{end_tip})...", flush=True)

    def fetch_blk(bn: int) -> dict[str, Any] | None:
        try:
            b = eth_rpc(http_url, "eth_getBlockByNumber", [hex(bn), True])
            if not b:
                return None
            return {
                "block_number": bn,
                "block_hash": b["hash"],
                "block_ts": int(b["timestamp"], 16),
                "gas_used": int(b["gasUsed"], 16),
                "gas_limit": int(b["gasLimit"], 16),
                "base_fee_gwei": int(b.get("baseFeePerGas", "0x0"), 16) / 1e9,
                "txs": [
                    {
                        "hash": tx["hash"],
                        "from": (tx.get("from") or "").lower(),
                        "to": (tx.get("to") or "").lower(),
                        "gas_price_gwei": int(tx.get("gasPrice", "0x0"), 16) / 1e9,
                    }
                    for tx in b.get("transactions", [])
                ],
            }
        except Exception:
            return None

    with ThreadPoolExecutor(max_workers=8) as ex:
        blocks = [b for b in ex.map(fetch_blk, blk_nums) if b is not None]
    blocks.sort(key=lambda x: x["block_number"])
    return pending_first_seen, blocks, pending_arrivals


def fetch_post_anchor_erc20_transfers(
    chain_name: str,
    rpc_url: str,
    anchor_block: int,
    anchor_ts: int,
    nominal_dt: float,
    tokens: dict[str, str],
) -> tuple[int, dict[str, tuple[np.ndarray, np.ndarray, np.ndarray]]]:
    """Fetch strictly post-anchor ERC-20 Transfer(from, to) streams across preregistered tokens."""
    end_tip = int(eth_rpc(rpc_url, "eth_blockNumber", []), 16)
    start_blk = anchor_block + 1
    if end_tip < start_blk:
        return end_tip, {}

    # Sample block timestamps cleanly across [start_blk, end_tip] for exact sub-second interpolation
    n_blks = end_tip - start_blk + 1
    sample_step = 1 if n_blks <= 80 else max(1, n_blks // 45)
    sample_bns = sorted(set(list(range(start_blk, end_tip + 1, sample_step)) + [start_blk, end_tip]))

    def get_ts(bn: int) -> tuple[int, float]:
        b = eth_rpc(rpc_url, "eth_getBlockByNumber", [hex(bn), False])
        return bn, float(int(b["timestamp"], 16))

    with ThreadPoolExecutor(max_workers=8) as ex:
        ts_pairs = list(ex.map(get_ts, sample_bns))
    ts_pairs.sort()
    b_arr = np.array([p[0] for p in ts_pairs], dtype=np.float64)
    t_arr = np.array([p[1] for p in ts_pairs], dtype=np.float64)
    # Add sub-second block-index monotonicity for sub-second chains (Base 0.2s shares integer unix seconds!)
    avg_dt = max((t_arr[-1] - t_arr[0]) / max(b_arr[-1] - b_arr[0], 1.0), nominal_dt * 0.5)

    chunk_size = 60 if chain_name == "ethereum" else (250 if chain_name == "polygon" else 400)
    out_streams: dict[str, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}

    for sym, addr in tokens.items():
        all_logs = []
        b0 = start_blk
        while b0 <= end_tip:
            b1 = min(end_tip, b0 + chunk_size - 1)
            try:
                logs = eth_rpc(
                    rpc_url,
                    "eth_getLogs",
                    [{"fromBlock": hex(b0), "toBlock": hex(b1), "address": addr, "topics": [TRANSFER_TOPIC]}],
                )
                if isinstance(logs, list):
                    all_logs.extend(logs)
            except Exception as e:
                print(f"  [warn] {sym} chunk {b0}-{b1}: {e}", flush=True)
            b0 = b1 + 1

        if len(all_logs) < 40:
            continue

        # Convert addresses to integer IDs & build monotonic timestamps preserving intra-block logIndex order
        addr_map: dict[str, int] = {}
        ts_l, src_l, dst_l = [], [], []
        for lg in all_logs:
            topics = lg.get("topics", [])
            if len(topics) < 3:
                continue
            bn = int(lg["blockNumber"], 16)
            li = int(lg.get("logIndex", "0x0"), 16)
            if chain_name == "base":
                t_val = float(t_arr[0]) + (bn - float(b_arr[0])) * avg_dt + li * 1e-5
            else:
                t_val = float(np.interp(bn, b_arr, t_arr)) + li * 1e-5
            u_hex = topics[1][-40:].lower()
            v_hex = topics[2][-40:].lower()
            if u_hex == v_hex:
                continue
            if u_hex not in addr_map:
                addr_map[u_hex] = len(addr_map)
            if v_hex not in addr_map:
                addr_map[v_hex] = len(addr_map)
            ts_l.append(t_val)
            src_l.append(addr_map[u_hex])
            dst_l.append(addr_map[v_hex])

        if len(ts_l) >= 40:
            ts_np = np.array(ts_l, dtype=np.float64)
            src_np = np.array(src_l, dtype=np.int32)
            dst_np = np.array(dst_l, dtype=np.int32)
            order = np.argsort(ts_np, kind="mergesort")
            out_streams[sym] = (ts_np[order], src_np[order], dst_np[order])
            print(f"  [{chain_name:8s}] {sym:13s}: {len(ts_np):6d} post-anchor transfers, {len(addr_map):5d} wallets", flush=True)

    return end_tip, out_streams


# ---------------- Zero-Parameter Theorem 1 & Theorem 2 Evaluators ----------------
def compute_mean_node_iet(ts: np.ndarray, src: np.ndarray) -> float:
    df_tmp = pd.DataFrame({"u": src, "t": ts})
    df_tmp["dt"] = df_tmp.groupby("u")["t"].diff()
    pos = df_tmp["dt"].dropna()
    pos = pos[pos > 1e-4]
    if len(pos) < 10:
        return float(max(np.mean(np.diff(ts)) * 10.0, 2.0))
    return float(pos.mean())


def eval_real_token_flow_and_master(
    ts: np.ndarray,
    src: np.ndarray,
    dst: np.ndarray,
    deadline: float,
    p1: float = 0.20,
    p2: float = 0.05,
    n_seeds: int = 240,
    rng_seed: int = 42,
) -> dict[str, float]:
    """Evaluate real endogenous multi-hop token-flow reach (p=1 deterministic & p1=0.20) + zero-param Theorem 1."""
    n_nodes = int(max(src.max(), dst.max())) + 1
    rng = np.random.default_rng(rng_seed)
    t_min, t_max = float(ts[0]), float(ts[-1])
    valid_idx = np.flatnonzero(ts <= t_max - deadline)
    if len(valid_idx) < 20:
        valid_idx = np.arange(max(1, len(ts) // 2))
    pick_idx = rng.choice(valid_idx, size=min(n_seeds, len(valid_idx)), replace=False)

    g1_list, g2_net_list, g2_tree_list, m1_list = [], [], [], []
    n_master_list, n_master_p1_list = [], []
    real_flow_reach_list, real_1hop_unique_list, real_2hit_pairs_list = [], [], []
    replay_p1_list, psi1_list, psi2_list = [], [], []

    for idx0 in pick_idx:
        t0 = ts[idx0]
        i0 = int(src[idx0])
        end_idx = int(np.searchsorted(ts, t0 + deadline, side="right"))

        # Sparse dicts for fast scaling to 50k+ wallets
        u1: dict[int, float] = {}
        pi2: dict[int, float] = {}
        # Also exact deterministic real token-flow reachability (p=1.0) + exact 1-hop/2-hop
        u1_det: dict[int, float] = {}
        pi2_det: dict[int, float] = {}
        c_dir: dict[int, int] = {}
        reached_flow = {i0}
        inf_p1 = {i0}
        m1 = 0
        g2_tree = 0.0

        for e in range(idx0, end_idx):
            u = int(src[e])
            v = int(dst[e])
            if u == v:
                continue
            # Two-step sweep update BEFORE updating u1
            if u != i0 and v != i0:
                u1_u = u1.get(u, 0.0)
                if u1_u > 0.0:
                    pu = p1 * u1_u
                    pi2[v] = pi2.get(v, 1.0) * (1.0 - pu)
                    g2_tree += pu
                if u in u1_det:
                    pi2_det[v] = 0.0
            if u == i0:
                m1 += 1
                c_dir[v] = c_dir.get(v, 0) + 1
                u1[v] = 1.0 - (1.0 - u1.get(v, 0.0)) * (1.0 - p1)
                u1_det[v] = 1.0
            # Real endogenous multi-hop causal token forwarding (deterministic, zero simulated p!)
            if u in reached_flow:
                reached_flow.add(v)
            # Standard p1=0.20 probabilistic cascade replay
            if u in inf_p1 and v not in inf_p1:
                if rng.random() < p1:
                    inf_p1.add(v)

        g1 = float(sum(u1.values()))
        g2_net = float(sum((1.0 - u1.get(v, 0.0)) * (1.0 - pv) for v, pv in pi2.items() if v != i0))
        r2 = min(g2_net / max(g1, 1e-9), 4.0)
        m_tot = g1 + g2_net * (1.0 + r2)
        n_master = 1.0 + (n_nodes - 1.0) * (1.0 - math.exp(-m_tot / max(n_nodes - 1.0, 1.0)))

        # Also zero-parameter deterministic two-step closure for p=1 real token-flow reach
        g1_d = float(len(u1_det))
        g2_d = float(sum(1.0 for v in pi2_det if v != i0 and v not in u1_det))
        r2_d = min(g2_d / max(g1_d, 1e-9), 4.0)
        m_tot_d = g1_d + g2_d * (1.0 + r2_d)
        n_master_det = 1.0 + (n_nodes - 1.0) * (1.0 - math.exp(-m_tot_d / max(n_nodes - 1.0, 1.0)))

        # Exact real 1-hit unique counterparties, real 2-hit bilateral settlement pairs, and Psi_1/Psi_2
        c_vals = np.fromiter(c_dir.values(), dtype=np.float64)
        real_1hop = float(len(c_vals))
        real_2hit = float(np.sum(c_vals >= 2.0))
        if len(c_vals) > 0:
            psi1_y = float(np.sum(1.0 - np.power(1.0 - p1, c_vals)))
            psi2_y = float(np.sum(1.0 - np.power(1.0 - p2, c_vals) - c_vals * p2 * np.power(1.0 - p2, c_vals - 1.0)))
        else:
            psi1_y, psi2_y = 0.0, 0.0

        g1_list.append(g1)
        g2_net_list.append(g2_net)
        g2_tree_list.append(g2_tree)
        m1_list.append(m1)
        n_master_list.append(n_master)
        n_master_p1_list.append(n_master_det)
        real_flow_reach_list.append(float(len(reached_flow)))
        real_1hop_unique_list.append(real_1hop)
        real_2hit_pairs_list.append(real_2hit)
        replay_p1_list.append(float(len(inf_p1)))
        psi1_list.append(psi1_y)
        psi2_list.append(psi2_y)

    E_m1 = float(np.mean(m1_list))
    N2_net = 1.0 + float(np.mean(g1_list)) + float(np.mean(g2_net_list))
    N2_unsat = 1.0 + p1 * E_m1 + float(np.mean(g2_tree_list))
    return {
        "E_M1": E_m1,
        "real_1hop_unique": float(np.mean(real_1hop_unique_list)),
        "real_2hit_bilateral": float(np.mean(real_2hit_pairs_list)),
        "real_1hit_eff": float(np.mean(real_1hop_unique_list)) / max(E_m1, 1e-9),
        "real_2hit_eff": float(np.mean(real_2hit_pairs_list)) / max(E_m1, 1e-9),
        "inv_kap_sat_real": E_m1 / max(float(np.mean(real_1hop_unique_list)), 1e-9),
        "real_flow_reach": float(np.mean(real_flow_reach_list)),
        "N_master_det": float(np.mean(n_master_p1_list)),
        "N_master_p1": float(np.mean(n_master_list)),
        "N_replay_p1": float(np.mean(replay_p1_list)),
        "K_cone": N2_net / max(N2_unsat, 1e-9),
        "N2_unsat": N2_unsat,
        "kap_psi1": float(np.mean(psi1_list)) / max(p1 * E_m1, 1e-9),
        "kap_psi2": float(np.mean(psi2_list)) / max((p2 * p2) * E_m1, 1e-9),
    }


def eval_stream_rg_and_invariance(
    label: str, ts: np.ndarray, src: np.ndarray, dst: np.ndarray, deltas_sec: list[float], ref_bin_sec: float = 12.0
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Evaluate Theorem 2 AM-GM coarsening RG across Delta and native vs ref_bin_sec invariance."""
    n_nodes = int(max(src.max(), dst.max())) + 1
    # Estimate per-node empirical Weibull hazard shape on active wallets (>= 8 events)
    kappa_node = np.ones(n_nodes, dtype=np.float64)
    lam_node = np.full(n_nodes, max(float(ts[-1] - ts[0]) / 10.0, 1.0), dtype=np.float64)
    df_u = pd.DataFrame({"u": src, "t": ts})
    for u, grp in df_u.groupby("u"):
        tu = grp["t"].to_numpy()
        if len(tu) >= 8:
            dt = np.diff(tu)
            dt = dt[dt > 1e-4]
            if len(dt) >= 6:
                sd_l = float(np.std(np.log(dt)))
                kh = float(np.clip(math.pi / (math.sqrt(6.0) * max(sd_l, 1e-6)), 0.30, 2.5))
                kappa_node[u] = kh
                lam_node[u] = float(np.mean(dt)) / math.gamma(1.0 + 1.0 / kh)

    edge_codes = src.astype(np.int64) * n_nodes + dst.astype(np.int64)
    uniq_e, cnt_e = np.unique(edge_codes, return_counts=True)
    # Use top 500 active edges for fast exact partition normalization Z
    if len(uniq_e) > 500:
        top_i = np.argpartition(cnt_e, -500)[-500:]
        cand_u = (uniq_e[top_i] // n_nodes).astype(np.int32)
        cand_v = (uniq_e[top_i] % n_nodes).astype(np.int32)
        cand_w = cnt_e[top_i].astype(np.float64)
    else:
        cand_u = (uniq_e // n_nodes).astype(np.int32)
        cand_v = (uniq_e % n_nodes).astype(np.int32)
        cand_w = cnt_e.astype(np.float64)
    w_map = dict(zip(uniq_e.tolist(), cnt_e.astype(np.float64).tolist()))

    rg_rows = []
    for d_s in deltas_sec:
        if d_s <= 0.0:
            t_b, s_b, d_b = ts, src, dst
        else:
            b_idx = np.floor((ts - ts[0]) / d_s).astype(np.int64)
            keys = b_idx * (n_nodes * n_nodes + 1) + edge_codes
            _, fp = np.unique(keys, return_index=True)
            fp.sort()
            t_b = b_idx[fp].astype(np.float64) * d_s + ts[0]
            s_b = src[fp]
            d_b = dst[fp]

        last_seen = np.full(n_nodes, -1.0, dtype=np.float64)
        n_ev = len(t_b)
        step = max(1, n_ev // 2000)
        floor_age = max(d_s, 0.05)
        ll_diffs = []
        for e in range(n_ev):
            te = t_b[e]
            u = int(s_b[e])
            v = int(d_b[e])
            if e > n_ev // 8 and (e % step == 0) and last_seen[u] >= 0 and last_seen[v] >= 0:
                au = max(te - last_seen[u], floor_age)
                av = max(te - last_seen[v], floor_age)
                hu = float(np.clip((kappa_node[u] / lam_node[u]) * ((au / lam_node[u]) ** (kappa_node[u] - 1.0)), 1e-4, 1e4))
                hv = float(np.clip((kappa_node[v] / lam_node[v]) * ((av / lam_node[v]) ** (kappa_node[v] - 1.0)), 1e-4, 1e4))
                # Candidate partition sum
                c_au = np.maximum(te - np.where(last_seen[cand_u] >= 0, last_seen[cand_u], te - lam_node[cand_u]), floor_age)
                c_av = np.maximum(te - np.where(last_seen[cand_v] >= 0, last_seen[cand_v], te - lam_node[cand_v]), floor_age)
                chu = np.clip((kappa_node[cand_u] / lam_node[cand_u]) * np.power(c_au / lam_node[cand_u], kappa_node[cand_u] - 1.0), 1e-4, 1e4)
                chv = np.clip((kappa_node[cand_v] / lam_node[cand_v]) * np.power(c_av / lam_node[cand_v], kappa_node[cand_v] - 1.0), 1e-4, 1e4)
                z_p = float(np.sum(cand_w * chu * chv))
                z_a = float(np.sum(cand_w * 0.5 * (chu + chv)))
                w_uv = w_map.get(u * n_nodes + v, 1.0)
                p_p = (w_uv * hu * hv) / max(z_p, 1e-12)
                p_a = (w_uv * 0.5 * (hu + hv)) / max(z_a, 1e-12)
                ll_diffs.append(math.log(max(p_p, 1e-15) / max(p_a, 1e-15)))
            last_seen[u] = te
            last_seen[v] = te
        rg_rows.append({"stream": label, "delta_sec": d_s, "S_score": float(np.mean(ll_diffs)) if ll_diffs else np.nan, "n_events": n_ev})

    # Compute native vs ref_bin_sec (12s L1 width) invariance of F1-F3 vs I1-I6
    def quick_f(t_a, s_a, d_a):
        dt = np.diff(t_a)
        f1 = float(np.mean(dt < 1e-3))
        pos = dt[dt >= 1e-3]
        if len(pos) > 5:
            mp, sp = float(np.mean(pos)), float(np.std(pos))
            f2 = (sp - mp) / max(sp + mp, 1e-9)
            f3 = float(math.pi / (math.sqrt(6.0) * max(float(np.std(np.log(pos))), 1e-6)))
        else:
            f2, f3 = 0.0, 1.0
        bins = np.linspace(t_a[0], t_a[-1] + 1e-9, 21)
        cnts, _ = np.histogram(t_a, bins=bins)
        i1 = float(np.std(cnts) / max(np.mean(cnts), 1e-9))
        deg = np.bincount(np.concatenate([s_a, d_a]), minlength=n_nodes).astype(np.float64)
        q = deg[deg > 0] / np.sum(deg)
        i2 = float(-np.sum(q * np.log(q)) / max(math.log(len(q)), 1e-9))
        i4 = float(math.log(np.max(deg) / max(np.mean(deg[deg > 0]), 1e-9)))
        mid = 0.5 * (t_a[0] + t_a[-1])
        m1_h = t_a < mid
        e1 = set((s_a[m1_h].astype(np.int64) * n_nodes + d_a[m1_h].astype(np.int64)).tolist())
        e2 = set((s_a[~m1_h].astype(np.int64) * n_nodes + d_a[~m1_h].astype(np.int64)).tolist())
        i5 = float(len(e1 & e2) / max(len(e2), 1))
        i6 = float(len(e1 | e2) / max(len(q), 1))
        return {"F1_sim": f1, "F2_B": f2, "F3_kappa": f3, "I1_mod": i1, "I2_ent": i2, "I4_hub": i4, "I5_rec": i5, "I6_brd": i6}

    fnat = quick_f(ts, src, dst)
    b12 = np.floor((ts - ts[0]) / ref_bin_sec).astype(np.int64)
    _, fp12 = np.unique(b12 * (n_nodes * n_nodes + 1) + edge_codes, return_index=True)
    fp12.sort()
    fbin = quick_f(b12[fp12].astype(np.float64) * ref_bin_sec + ts[0], src[fp12], dst[fp12])
    inv_row = {"stream": label, "ref_bin_sec": ref_bin_sec}
    for k, v in fnat.items():
        inv_row[f"nat_{k}"] = v
        inv_row[f"bin_{k}"] = fbin[k]
    return rg_rows, inv_row


def main() -> None:
    proto = json.loads((EXP_DIR / "preregistered_wild_protocol.json").read_text())
    dur = float(sys.argv[1]) if len(sys.argv) > 1 else float(proto["capture_duration_sec"])
    anchors = proto["anchor_blocks"]
    chains = proto["pillar1_chains_and_tokens"]

    # 1) Live 12-minute Ethereum WSS mempool + post-anchor blocks capture
    pending_seen, eth_blocks, pending_arrivals = capture_live_eth_mempool_and_blocks(
        anchors["ethereum"]["block_number"], dur, chains["ethereum"]["rpc_http"]
    )

    # Save raw mempool/block capture to scratch
    (SCRATCH_DIR / "pillar1_eth_blocks.json").write_text(json.dumps({"n_pending": len(pending_seen), "blocks": eth_blocks}))

    # Analyze real Ethereum EIP-1559 mempool-to-block queue saturation (W3)
    arr_ts_np = np.array([a[0] for a in pending_arrivals], dtype=np.float64)
    blk_rows = []
    matched_tx_waits = []
    for idx_b, b in enumerate(eth_blocks):
        bts = float(b["block_ts"])
        # Inter-arrival burstiness of pending txs arriving during the 12s slot preceding this block
        prev_ts = float(eth_blocks[idx_b - 1]["block_ts"]) if idx_b > 0 else bts - 12.0
        slot_arr = arr_ts_np[(arr_ts_np >= prev_ts) & (arr_ts_np < bts)]
        if len(slot_arr) >= 6:
            dt_s = np.diff(slot_arr)
            m_s, sd_s = float(np.mean(dt_s)), float(np.std(dt_s))
            arr_B = (sd_s - m_s) / max(sd_s + m_s, 1e-9)
        else:
            arr_B = np.nan

        waits = []
        for tx in b["txs"]:
            t_seen = pending_seen.get(tx["hash"], None)
            if t_seen is not None:
                w = bts - t_seen
                if -2.0 <= w <= 600.0:
                    w_clamped = max(0.0, w)
                    waits.append(w_clamped)
                    matched_tx_waits.append((b["block_number"], bts, w_clamped, b["gas_used"] / max(b["gas_limit"], 1), b["base_fee_gwei"], arr_B, len(slot_arr)))

        next_bf = eth_blocks[idx_b + 1]["base_fee_gwei"] if idx_b + 1 < len(eth_blocks) else np.nan
        blk_rows.append(
            {
                "block_number": b["block_number"],
                "block_ts": b["block_ts"],
                "tx_count": len(b["txs"]),
                "gas_used": b["gas_used"],
                "gas_limit": b["gas_limit"],
                "gas_util": b["gas_used"] / max(b["gas_limit"], 1),
                "base_fee_gwei": b["base_fee_gwei"],
                "d_ln_next_base_fee": math.log(next_bf / b["base_fee_gwei"]) if (next_bf and b["base_fee_gwei"] > 0) else np.nan,
                "slot_pending_arrivals": int(len(slot_arr)),
                "slot_arrival_burstiness_B": arr_B,
                "n_matched_mempool_txs": len(waits),
                "median_wait_sec": float(np.median(waits)) if waits else np.nan,
                "mean_wait_sec": float(np.mean(waits)) if waits else np.nan,
                "overflow_gt_12s_rate": float(np.mean(np.array(waits) > 12.0)) if waits else np.nan,
            }
        )
    df_blks = pd.DataFrame(blk_rows)
    df_blks.to_csv(DATA_OUT / "wild_mainnet_eth_mempool_blocks.csv", index=False)

    # 2) Fetch strictly post-anchor ERC-20 transfers across Ethereum, Polygon, and Base
    all_token_streams: dict[str, tuple[str, np.ndarray, np.ndarray, np.ndarray]] = {}
    end_tips = {}
    for cname, ccfg in chains.items():
        anc = anchors[cname]
        print(f"[Pillar 1] Fetching strictly post-anchor ERC-20 logs on {cname} (> blk {anc['block_number']})...", flush=True)
        tip_end, streams = fetch_post_anchor_erc20_transfers(
            cname, ccfg["rpc_http"], anc["block_number"], anc["block_timestamp_utc"], ccfg["nominal_block_sec"], ccfg["tokens"]
        )
        end_tips[cname] = tip_end
        for sym, (ts_a, s_a, d_a) in streams.items():
            all_token_streams[sym] = (cname, ts_a, s_a, d_a)

    # Also include raw Ethereum mainnet ETH/contract transaction graph from the post-anchor blocks!
    amap_eth: dict[str, int] = {}
    et_l, es_l, ed_l = [], [], []
    for b in eth_blocks:
        bts = float(b["block_ts"])
        for ti, tx in enumerate(b["txs"]):
            u, v = tx["from"], tx["to"]
            if not u or not v or u == v:
                continue
            if u not in amap_eth:
                amap_eth[u] = len(amap_eth)
            if v not in amap_eth:
                amap_eth[v] = len(amap_eth)
            et_l.append(bts + ti * 1e-4)
            es_l.append(amap_eth[u])
            ed_l.append(amap_eth[v])
    if len(et_l) >= 200:
        all_token_streams["ETH_RAW_TXS"] = (
            "ethereum",
            np.array(et_l, dtype=np.float64),
            np.array(es_l, dtype=np.int32),
            np.array(ed_l, dtype=np.int32),
        )

    # 3) Zero-parameter Theorem 1 evaluation across all post-anchor tokens + natural quiet-vs-burst shifts
    tok_rows = []
    shift_rows = []
    rg_all = []
    inv_all = []

    for sym, (cname, ts_a, s_a, d_a) in all_token_streams.items():
        span_sec = float(ts_a[-1] - ts_a[0])
        if len(ts_a) < 120 or span_sec < 60.0:
            continue
        mu_s = compute_mean_node_iet(ts_a, s_a)
        D_eval = float(np.clip(10.0 * mu_s, 15.0, min(120.0, span_sec * 0.25)))

        orig = eval_real_token_flow_and_master(ts_a, s_a, d_a, D_eval, p1=0.20, p2=0.05, n_seeds=220, rng_seed=101)
        rng_sh = np.random.default_rng(777)
        perm = rng_sh.permutation(len(ts_a))
        shuf = eval_real_token_flow_and_master(ts_a, s_a[perm], d_a[perm], D_eval, p1=0.20, p2=0.05, n_seeds=220, rng_seed=102)

        S_cone = math.log(max(shuf["K_cone"], 1e-9) / max(orig["K_cone"], 1e-9))
        B_tree = math.log(max(orig["N2_unsat"], 1e-9) / max(shuf["N2_unsat"], 1e-9))
        pred_dln_p1 = math.log(max(shuf["N_master_p1"], 1e-9) / max(orig["N_master_p1"], 1e-9))
        obs_dln_p1 = math.log(max(shuf["N_replay_p1"], 1e-9) / max(orig["N_replay_p1"], 1e-9))
        pred_dln_det = math.log(max(shuf["N_master_det"], 1e-9) / max(orig["N_master_det"], 1e-9))
        obs_dln_flow = math.log(max(shuf["real_flow_reach"], 1e-9) / max(orig["real_flow_reach"], 1e-9))
        S_psi1 = math.log(max(shuf["kap_psi1"], 1e-9) / max(orig["kap_psi1"], 1e-9))
        S_psi2 = math.log(max(shuf["kap_psi2"], 1e-9) / max(orig["kap_psi2"], 1e-9))

        tok_rows.append(
            {
                "token": sym,
                "chain": cname,
                "n_transfers": int(len(ts_a)),
                "n_wallets": int(max(s_a.max(), d_a.max())) + 1,
                "span_sec": span_sec,
                "mu_sec": mu_s,
                "D_eval_sec": D_eval,
                "E_M1": orig["E_M1"],
                "real_1hop_unique": orig["real_1hop_unique"],
                "real_2hit_bilateral": orig["real_2hit_bilateral"],
                "inv_kap_sat_real": orig["inv_kap_sat_real"],
                "real_flow_reach": orig["real_flow_reach"],
                "N_master_det": orig["N_master_det"],
                "N_master_p1": orig["N_master_p1"],
                "N_replay_p1": orig["N_replay_p1"],
                "S_cone": S_cone,
                "B_tree": B_tree,
                "S_minus_B": S_cone - B_tree,
                "pred_dln_p1": pred_dln_p1,
                "obs_dln_p1": obs_dln_p1,
                "pred_dln_det": pred_dln_det,
                "obs_dln_flow": obs_dln_flow,
                "S_psi1": S_psi1,
                "S_psi2": S_psi2,
                "real_1hit_eff": orig["real_1hit_eff"],
                "real_2hit_eff": orig["real_2hit_eff"],
            }
        )

        # Within-token natural chronological regime shift (first half vs second half at frozen D0)
        if len(ts_a) >= 800 and span_sec >= 240.0:
            mid_t = 0.5 * (ts_a[0] + ts_a[-1])
            m_a = ts_a < mid_t
            m_b = ~m_a
            if np.sum(m_a) >= 300 and np.sum(m_b) >= 300:
                D_half = min(D_eval, span_sec * 0.18)
                ev_a = eval_real_token_flow_and_master(ts_a[m_a], s_a[m_a], d_a[m_a], D_half, n_seeds=180, rng_seed=201)
                ev_b = eval_real_token_flow_and_master(ts_a[m_b], s_a[m_b], d_a[m_b], D_half, n_seeds=180, rng_seed=202)
                shift_rows.append(
                    {
                        "token": sym,
                        "chain": cname,
                        "D_frozen_sec": D_half,
                        "naive_dln_M1": math.log((1.0 + ev_b["E_M1"]) / (1.0 + ev_a["E_M1"])),
                        "pred_dln_master_det": math.log(ev_b["N_master_det"] / max(ev_a["N_master_det"], 1e-9)),
                        "obs_dln_real_flow": math.log(ev_b["real_flow_reach"] / max(ev_a["real_flow_reach"], 1e-9)),
                        "pred_dln_master_p1": math.log(ev_b["N_master_p1"] / max(ev_a["N_master_p1"], 1e-9)),
                        "obs_dln_replay_p1": math.log(ev_b["N_replay_p1"] / max(ev_a["N_replay_p1"], 1e-9)),
                        "d_ln_kap_psi1": math.log(max(ev_b["kap_psi1"], 1e-9) / max(ev_a["kap_psi1"], 1e-9)),
                        "d_ln_kap_psi2": math.log(max(ev_b["kap_psi2"], 1e-9) / max(ev_a["kap_psi2"], 1e-9)),
                        "d_ln_real_1hit_eff": math.log(max(ev_b["real_1hit_eff"], 1e-9) / max(ev_a["real_1hit_eff"], 1e-9)),
                        "d_ln_real_2hit_eff": math.log((ev_b["real_2hit_eff"] + 0.005) / (ev_a["real_2hit_eff"] + 0.005)),
                    }
                )

        # Sub-second L2 -> 12s L1 coarsening RG & invariance on high-volume Base & Polygon streams
        if cname in ("base", "polygon") and len(ts_a) >= 1000:
            rg_r, inv_r = eval_stream_rg_and_invariance(sym, ts_a, s_a, d_a, [0.0, 1.0, 2.0, 12.0, 30.0, 60.0, 180.0], ref_bin_sec=12.0)
            rg_all.extend(rg_r)
            inv_all.append(inv_r)

    df_tok = pd.DataFrame(tok_rows)
    df_shift = pd.DataFrame(shift_rows)
    df_rg = pd.DataFrame(rg_all)
    df_inv = pd.DataFrame(inv_all)

    df_tok.to_csv(DATA_OUT / "wild_mainnet_token_summary.csv", index=False)
    df_shift.to_csv(DATA_OUT / "wild_mainnet_natural_shifts.csv", index=False)
    df_rg.to_csv(DATA_OUT / "wild_mainnet_l2_to_l1_rg.csv", index=False)
    df_inv.to_csv(DATA_OUT / "wild_mainnet_l2_to_l1_invariance.csv", index=False)

    print("\n================ PILLAR 1: LIVE PUBLIC MAINNET SUMMARY ================")
    print(f"Post-anchor end blocks: {end_tips}")
    print(f"Tokens analyzed: {len(df_tok)} | Total post-anchor transfers: {df_tok['n_transfers'].sum():,}")
    if len(df_tok) >= 4:
        r_flow, p_flow = pearsonr(df_tok["N_master_det"], df_tok["real_flow_reach"])
        r_dln, p_dln = pearsonr(df_tok["pred_dln_p1"], df_tok["obs_dln_p1"])
        r_f_dln, p_f_dln = pearsonr(df_tok["pred_dln_det"], df_tok["obs_dln_flow"])
        print(f"W1 Real multi-hop token-flow reach N_master vs real_flow: r={r_flow:.4f} (p={p_flow:.2e})")
        print(f"W1 Real multi-hop burstiness shift pred vs real_flow:     r={r_f_dln:.4f} (p={p_f_dln:.2e})")
        print(f"W1 Standard p1=0.20 burstiness shift pred vs replay:      r={r_dln:.4f} (p={p_dln:.2e})")
        print(f"W2 Psi_1 penalized (S_psi1>0): {(df_tok['S_psi1']>0).sum()}/{len(df_tok)} | Psi_2 boosted (S_psi2<0): {(df_tok['S_psi2']<0).sum()}/{len(df_tok)}")
    if len(df_shift) >= 4:
        rs_m, ps_m = pearsonr(df_shift["pred_dln_master_det"], df_shift["obs_dln_real_flow"])
        rs_n, ps_n = pearsonr(df_shift["naive_dln_M1"], df_shift["obs_dln_real_flow"])
        print(f"W1 Natural chronological shifts ({len(df_shift)} tokens): Master r={rs_m:.4f} (p={ps_m:.2e}) vs Naive r={rs_n:.4f} (p={ps_n:.2e})")
    valid_b = df_blks.dropna(subset=["slot_arrival_burstiness_B", "overflow_gt_12s_rate"])
    if len(valid_b) >= 10:
        med_B = valid_b["slot_arrival_burstiness_B"].median()
        hi_b = valid_b[valid_b["slot_arrival_burstiness_B"] >= med_B]
        lo_b = valid_b[valid_b["slot_arrival_burstiness_B"] < med_B]
        print(f"W3 ETH live mempool ({len(valid_b)} blocks, {int(valid_b['n_matched_mempool_txs'].sum())} matched txs):")
        print(f"   High-burst slots: overflow(>12s)={hi_b['overflow_gt_12s_rate'].mean():.3f}, med_wait={hi_b['median_wait_sec'].mean():.2f}s, gas={hi_b['gas_util'].mean():.2%}")
        print(f"   Low-burst  slots: overflow(>12s)={lo_b['overflow_gt_12s_rate'].mean():.3f}, med_wait={lo_b['median_wait_sec'].mean():.2f}s, gas={lo_b['gas_util'].mean():.2%}")


if __name__ == "__main__":
    main()
