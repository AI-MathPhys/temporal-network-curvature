#!/usr/bin/env python3
"""Pillar 2: Strictly prospective live capture & zero-parameter analysis of uncontrolled
global Internet routing (RIPE RIS BGP) and live human streams (Bluesky Jetstream + Wikimedia SSE).

Zero control over any actor; zero simulated contagion or queues.
"""

from __future__ import annotations

import base64
from collections import defaultdict
import json
import math
import os
from pathlib import Path
import socket
import ssl
import struct
import sys
import threading
import time
from typing import Any
import urllib.request

import numpy as np
import pandas as pd
from scipy.stats import fisher_exact, mannwhitneyu, pearsonr, spearmanr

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


# ---------------- Minimal TLS WebSocket helper for Bluesky Jetstream ----------------
def ws_connect(host: str, path: str) -> ssl.SSLSocket:
    ctx = ssl.create_default_context()
    sock = ctx.wrap_socket(socket.create_connection((host, 443), timeout=10), server_hostname=host)
    key = base64.b64encode(os.urandom(16)).decode()
    sock.sendall(
        (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}\r\n"
            f"Upgrade: websocket\r\n"
            f"Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            f"Sec-WebSocket-Version: 13\r\n\r\n"
        ).encode()
    )
    resp = b""
    while b"\r\n\r\n" not in resp:
        chunk = sock.recv(1024)
        if not chunk:
            raise ConnectionError("WS EOF")
        resp += chunk
    if b"101" not in resp.split(b"\r\n")[0]:
        raise ConnectionError(f"WS handshake failed: {resp[:120]!r}")
    return sock


def _recv_exact(sock: ssl.SSLSocket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        c = sock.recv(n - len(buf))
        if not c:
            raise ConnectionError("WS EOF")
        buf.extend(c)
    return bytes(buf)


def ws_recv_text(sock: ssl.SSLSocket) -> str | None:
    msg = bytearray()
    while True:
        hdr = _recv_exact(sock, 2)
        fin = (hdr[0] & 0x80) != 0
        opcode = hdr[0] & 0x0F
        masked = (hdr[1] & 0x80) != 0
        ln = hdr[1] & 0x7F
        if ln == 126:
            ln = struct.unpack("!H", _recv_exact(sock, 2))[0]
        elif ln == 127:
            ln = struct.unpack("!Q", _recv_exact(sock, 8))[0]
        mk = _recv_exact(sock, 4) if masked else None
        pl = _recv_exact(sock, ln) if ln > 0 else b""
        if mk:
            pl = bytes(b ^ mk[i & 3] for i, b in enumerate(pl))
        if opcode == 0x8:
            return None
        if opcode == 0x9:
            mask = os.urandom(4)
            p = pl[:125]
            sock.sendall(bytes([0x8A, 0x80 | len(p)]) + mask + bytes(b ^ mask[i & 3] for i, b in enumerate(p)))
            continue
        if opcode == 0xA:
            continue
        msg.extend(pl)
        if fin:
            return msg.decode("utf-8", errors="ignore")


# ---------------- Live Stream Capture Threads ----------------
def capture_ripe_bgp(duration_sec: float, out_list: list[tuple[float, int, int, str, int]], max_events: int = 250000) -> None:
    """Capture live global BGP UPDATE messages from RIPE RIS Live HTTP JSON stream."""
    url = "https://ris-live.ripe.net/v1/stream/?format=json"
    t_end = time.time() + duration_sec
    print(f"[Pillar 2 - BGP] Streaming live RIPE RIS global BGP updates for {duration_sec:.0f}s...", flush=True)
    while time.time() < t_end and len(out_list) < max_events:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "tn-prospective/1.0"})
            with urllib.request.urlopen(req, timeout=15) as r:
                for raw_line in r:
                    if time.time() >= t_end or len(out_list) >= max_events:
                        break
                    try:
                        obj = json.loads(raw_line)
                    except Exception:
                        continue
                    if obj.get("type") != "ris_message":
                        continue
                    d = obj.get("data", {})
                    if d.get("type") != "UPDATE":
                        continue
                    ts = float(d.get("timestamp", time.time()))
                    peer_asn = int(d.get("peer_asn") or 0)
                    path = d.get("path") or []
                    origin_asn = int(path[-1]) if (path and isinstance(path[-1], int)) else 0
                    # Announcements (type=1)
                    for ann in d.get("announcements") or []:
                        for pfx in (ann.get("prefixes") or [])[:4]:
                            out_list.append((ts, peer_asn, origin_asn, str(pfx), 1))
                    # Withdrawals (type=0)
                    for pfx in (d.get("withdrawals") or [])[:4]:
                        out_list.append((ts, peer_asn, origin_asn, str(pfx), 0))
        except Exception as e:
            print(f"[Pillar 2 - BGP] Reconnect ({type(e).__name__}: {str(e)[:55]})", flush=True)
            time.sleep(2.0)
    print(f"[Pillar 2 - BGP] Done: {len(out_list):,} live BGP prefix updates captured.", flush=True)


def capture_bluesky(
    duration_sec: float,
    interactions: list[tuple[float, str, str, str]],
    max_events: int = 250000,
) -> None:
    """Capture live Bluesky human reply & repost directed interactions via Jetstream WS."""
    host = "jetstream2.us-east.bsky.network"
    path = "/subscribe?wantedCollections=app.bsky.feed.post&wantedCollections=app.bsky.feed.repost"
    t_end = time.time() + duration_sec
    print(f"[Pillar 2 - Bluesky] Streaming live Jetstream human replies & reposts for {duration_sec:.0f}s...", flush=True)
    while time.time() < t_end and len(interactions) < max_events:
        sock = None
        try:
            sock = ws_connect(host, path)
            sock.settimeout(5.0)
            while time.time() < t_end and len(interactions) < max_events:
                try:
                    raw = ws_recv_text(sock)
                except socket.timeout:
                    continue
                if raw is None:
                    break
                try:
                    ev = json.loads(raw)
                except Exception:
                    continue
                if ev.get("kind") != "commit":
                    continue
                c = ev.get("commit", {})
                if c.get("operation") != "create":
                    continue
                actor = ev.get("did", "")
                ts = float(ev.get("time_us", int(time.time() * 1e6))) * 1e-6
                col = c.get("collection", "")
                rec = c.get("record", {})
                if col == "app.bsky.feed.post":
                    reply = rec.get("reply")
                    if isinstance(reply, dict):
                        p_uri = (reply.get("parent") or {}).get("uri", "")
                        if p_uri.startswith("at://"):
                            parts = p_uri[5:].split("/")
                            if parts and parts[0] and parts[0] != actor:
                                interactions.append((ts, actor, parts[0], "reply"))
                elif col == "app.bsky.feed.repost":
                    s_uri = (rec.get("subject") or {}).get("uri", "")
                    if s_uri.startswith("at://"):
                        parts = s_uri[5:].split("/")
                        if parts and parts[0] and parts[0] != actor:
                            interactions.append((ts, actor, parts[0], "repost"))
        except Exception as e:
            print(f"[Pillar 2 - Bluesky] Reconnect ({type(e).__name__}: {str(e)[:55]})", flush=True)
            time.sleep(2.0)
        finally:
            if sock:
                try:
                    sock.close()
                except Exception:
                    pass
    print(f"[Pillar 2 - Bluesky] Done: {len(interactions):,} live human directed interactions captured.", flush=True)


def capture_wikimedia(duration_sec: float, edits: list[tuple[float, str, int, str, str]], max_events: int = 120000) -> None:
    """Capture live Wikimedia global edits via SSE stream."""
    url = "https://stream.wikimedia.org/v2/stream/recentchange"
    t_end = time.time() + duration_sec
    print(f"[Pillar 2 - Wiki] Streaming live Wikimedia SSE edits for {duration_sec:.0f}s...", flush=True)
    while time.time() < t_end and len(edits) < max_events:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "tn-prospective/1.0"})
            with urllib.request.urlopen(req, timeout=15) as r:
                for raw_line in r:
                    if time.time() >= t_end or len(edits) >= max_events:
                        break
                    line = raw_line.decode("utf-8", errors="ignore").strip()
                    if not line.startswith("data: "):
                        continue
                    try:
                        d = json.loads(line[6:])
                    except Exception:
                        continue
                    if d.get("type") not in ("edit", "new"):
                        continue
                    ts = float(d.get("timestamp", time.time()))
                    user = str(d.get("user", ""))
                    is_bot = 1 if d.get("bot") else 0
                    wiki = str(d.get("wiki", ""))
                    title = f"{wiki}:{d.get('title', '')}"
                    if user and title:
                        edits.append((ts, user, is_bot, title, wiki))
        except Exception as e:
            print(f"[Pillar 2 - Wiki] Reconnect ({type(e).__name__}: {str(e)[:55]})", flush=True)
            time.sleep(2.0)
    print(f"[Pillar 2 - Wiki] Done: {len(edits):,} live Wikimedia edits captured.", flush=True)


# ---------------- Analysis Routines (Zero Simulation!) ----------------
def analyze_bgp(bgp_events: list[tuple[float, int, int, str, int]]) -> dict[str, Any]:
    """Analyze real AS-level prefix propagation, 1-hit vs 2-hit route-flapping, & Theorem 1/2."""
    df = pd.DataFrame(bgp_events, columns=["ts", "peer_asn", "origin_asn", "prefix", "is_ann"])
    df = df.sort_values("ts").reset_index(drop=True)
    t0 = float(df["ts"].iloc[0])
    df["t_rel"] = df["ts"] - t0

    # 1) Per-prefix real AS propagation reach vs naive update volume & 2-hit route-flap oscillation
    # Split into 30-second non-overlapping prefix episodes (exact endogenous real BGP propagation!)
    df["ep_bin"] = (df["t_rel"] // 30.0).astype(np.int64)
    pfx_ep = df.groupby(["ep_bin", "prefix"]).agg(
        raw_updates=("peer_asn", "size"),
        unique_peer_asns=("peer_asn", "nunique"),
        withdrawals=("is_ann", lambda s: int(np.sum(s == 0))),
    ).reset_index()
    # Count real 2-hit flapping peers per (ep_bin, prefix): peer_asns sending >= 2 updates for same prefix in 30s
    pair_cnts = df.groupby(["ep_bin", "prefix", "peer_asn"]).size().reset_index(name="c")
    flaps = pair_cnts[pair_cnts["c"] >= 2].groupby(["ep_bin", "prefix"]).size().reset_index(name="flapping_peers_2hit")
    pfx_ep = pfx_ep.merge(flaps, on=["ep_bin", "prefix"], how="left")
    pfx_ep["flapping_peers_2hit"] = pfx_ep["flapping_peers_2hit"].fillna(0).astype(int)
    pfx_ep["inv_kap_sat_real"] = pfx_ep["raw_updates"] / np.maximum(pfx_ep["unique_peer_asns"], 1)
    pfx_ep["eff_1hit_reach"] = pfx_ep["unique_peer_asns"] / np.maximum(pfx_ep["raw_updates"], 1)
    pfx_ep["eff_2hit_flap"] = pfx_ep["flapping_peers_2hit"] / np.maximum(pfx_ep["raw_updates"], 1)

    # Minute-by-minute natural BGP storm vs quiet contrasts (strictly endogenous!)
    df["minute"] = (df["t_rel"] // 60.0).astype(np.int64)
    min_agg = []
    for m, gm in df.groupby("minute"):
        if len(gm) < 200:
            continue
        pc = gm.groupby(["prefix", "peer_asn"]).size()
        n_upd = int(len(gm))
        u_pairs = int(len(pc))
        f2_pairs = int(np.sum(pc >= 2))
        eff1 = u_pairs / max(n_upd, 1)
        eff2 = f2_pairs / max(n_upd, 1)
        min_agg.append({"minute": int(m), "raw_updates": n_upd, "unique_prefix_as": u_pairs, "flap_2hit_as": f2_pairs, "eff_1hit": eff1, "eff_2hit": eff2, "inv_kap_sat": n_upd / max(u_pairs, 1)})
    df_min = pd.DataFrame(min_agg)
    df_min.to_csv(DATA_OUT / "wild_bgp_minute_summary.csv", index=False)

    # Also evaluate Theorem 1 on the real peer_asn -> origin_asn BGP temporal network
    valid_as = df[(df["peer_asn"] > 0) & (df["origin_asn"] > 0) & (df["peer_asn"] != df["origin_asn"])].copy()
    as_ids = pd.Index(np.unique(np.concatenate([valid_as["peer_asn"].to_numpy(), valid_as["origin_asn"].to_numpy()])))
    src_as = as_ids.get_indexer(valid_as["origin_asn"].to_numpy()).astype(np.int32)
    dst_as = as_ids.get_indexer(valid_as["peer_asn"].to_numpy()).astype(np.int32)
    ts_as = valid_as["t_rel"].to_numpy(dtype=np.float64)

    # Import exact evaluators from Pillar 1
    sys.path.insert(0, str(EXP_DIR))
    from pillar1_mainnet_capture_and_analyze import eval_real_token_flow_and_master, eval_stream_rg_and_invariance

    orig_bgp = eval_real_token_flow_and_master(ts_as, src_as, dst_as, deadline=30.0, p1=0.20, p2=0.05, n_seeds=220, rng_seed=301)
    perm = np.random.default_rng(302).permutation(len(ts_as))
    shuf_bgp = eval_real_token_flow_and_master(ts_as, src_as[perm], dst_as[perm], deadline=30.0, p1=0.20, p2=0.05, n_seeds=220, rng_seed=303)
    rg_bgp, inv_bgp = eval_stream_rg_and_invariance("RIPE_RIS_BGP", ts_as, src_as, dst_as, [0.0, 0.5, 2.0, 10.0, 30.0, 120.0], ref_bin_sec=10.0)

    r_mir, p_mir = (pearsonr(df_min["eff_1hit"], df_min["eff_2hit"]) if len(df_min) >= 4 else (np.nan, np.nan))
    res = {
        "system": "RIPE_RIS_BGP",
        "n_events": int(len(df)),
        "n_unique_prefixes": int(df["prefix"].nunique()),
        "n_unique_peer_asns": int(df["peer_asn"].nunique()),
        "mean_inv_kap_sat_prefix30s": float(pfx_ep["inv_kap_sat_real"].mean()),
        "pct_prefix_episodes_saturated": float(np.mean(pfx_ep["inv_kap_sat_real"] > 1.5)),
        "minute_psi1_vs_psi2_r": float(r_mir),
        "minute_psi1_vs_psi2_p": float(p_mir),
        "S_cone_minus_B_tree": math.log(shuf_bgp["K_cone"] / max(orig_bgp["K_cone"], 1e-9)) - math.log(orig_bgp["N2_unsat"] / max(shuf_bgp["N2_unsat"], 1e-9)),
        "pred_dln_N": math.log(shuf_bgp["N_master_p1"] / max(orig_bgp["N_master_p1"], 1e-9)),
        "obs_dln_N": math.log(shuf_bgp["N_replay_p1"] / max(orig_bgp["N_replay_p1"], 1e-9)),
        "S_psi1": math.log(shuf_bgp["kap_psi1"] / max(orig_bgp["kap_psi1"], 1e-9)),
        "S_psi2": math.log(shuf_bgp["kap_psi2"] / max(orig_bgp["kap_psi2"], 1e-9)),
        "rg_rows": rg_bgp,
        "inv_row": inv_bgp,
    }
    return res


def analyze_bluesky(interactions: list[tuple[float, str, str, str]]) -> dict[str, Any]:
    """Analyze real human attention-queue cap Psi_K, reply/repost reach, & Theorem 1/2 on Bluesky."""
    df = pd.DataFrame(interactions, columns=["ts", "src_did", "dst_did", "kind"])
    df = df.sort_values("ts").reset_index(drop=True)
    t0 = float(df["ts"].iloc[0])
    t_max = float(df["ts"].iloc[-1])
    df["t_rel"] = df["ts"] - t0
    span = t_max - t0

    # 1) REAL HUMAN ATTENTION QUEUE CAP (Psi_K = min(L, K)) — ZERO SIMULATION!
    # For every human recipient u receiving replies during [0, span - 180s], record whether u actually
    # replied back to the sender within 180s, and compare incoming replies that arrived in a BURST
    # (another incoming reply to u within +-15s) vs SPACED (nearest other incoming reply > 60s away),
    # stratified cleanly by exact total incoming reply load L!
    replies = df[df["kind"] == "reply"].copy()
    # Index outgoing replies by (src_did, dst_did) -> sorted t_rel array
    out_times: dict[tuple[str, str], list[float]] = defaultdict(list)
    for tr, u, v in zip(replies["t_rel"], replies["src_did"], replies["dst_did"]):
        out_times[(u, v)].append(float(tr))

    cutoff = max(span - 180.0, span * 0.5)
    q_rows = []
    for dst_u, grp in replies.groupby("dst_did"):
        g_cut = grp[grp["t_rel"] <= cutoff]
        L_tot = int(len(g_cut))
        if L_tot < 2:
            continue
        ts_u = g_cut["t_rel"].to_numpy(dtype=np.float64)
        srcs_u = g_cut["src_did"].to_numpy()
        # Also count local 15-second burst arrival load L_15s around each incoming reply!
        for i in range(L_tot):
            ti = ts_u[i]
            si = srcs_u[i]
            l_15 = int(np.sum(np.abs(ts_u - ti) <= 15.0))
            # Did dst_u actually reply back to si within (ti, ti + 180s]?
            resp_list = out_times.get((dst_u, si), [])
            replied = 1 if any(ti < rt <= ti + 180.0 for rt in resp_list) else 0
            q_rows.append({"recipient": dst_u, "L_total": L_tot, "L_15s_burst": l_15, "replied_180s": replied})

    df_q = pd.DataFrame(q_rows)
    # Bin by local 15-second incoming burst load (1 = spaced, 2 = pair burst, 3-4 = cluster, 5+ = flood)
    q_summary = []
    if len(df_q) > 0:
        for lbl, lo, hi in [("1 (spaced)", 1, 1), ("2", 2, 2), ("3-4", 3, 4), ("5-9", 5, 9), ("10+", 10, 100000)]:
            sub = df_q[(df_q["L_15s_burst"] >= lo) & (df_q["L_15s_burst"] <= hi)]
            if len(sub) >= 10:
                p_rep = float(sub["replied_180s"].mean())
                se = math.sqrt(p_rep * (1.0 - p_rep) / len(sub))
                q_summary.append({"burst_bin": lbl, "n_incoming": int(len(sub)), "reply_back_rate": p_rep, "se": se, "mean_L_total": float(sub["L_total"].mean())})
        # Also exact matched-load test (strictly fixed L_total in [2, 5]): bursty (L_15s >= 2) vs spaced (L_15s == 1)
        matched = df_q[(df_q["L_total"] >= 2) & (df_q["L_total"] <= 5)]
        m_spaced = matched[matched["L_15s_burst"] == 1]
        m_burst = matched[matched["L_15s_burst"] >= 2]
        if len(m_spaced) >= 20 and len(m_burst) >= 20:
            a1, a0 = int(m_spaced["replied_180s"].sum()), int(len(m_spaced) - m_spaced["replied_180s"].sum())
            b1, b0 = int(m_burst["replied_180s"].sum()), int(len(m_burst) - m_burst["replied_180s"].sum())
            _, p_matched = fisher_exact([[a1, a0], [b1, b0]])
            matched_spaced_rate = float(m_spaced["replied_180s"].mean())
            matched_burst_rate = float(m_burst["replied_180s"].mean())
        else:
            p_matched, matched_spaced_rate, matched_burst_rate = np.nan, np.nan, np.nan
    else:
        p_matched, matched_spaced_rate, matched_burst_rate = np.nan, np.nan, np.nan

    pd.DataFrame(q_summary).to_csv(DATA_OUT / "wild_bluesky_human_queue.csv", index=False)

    # 2) Theorem 1 & Theorem 2 on the live Bluesky directed human interaction stream
    dids = pd.Index(np.unique(np.concatenate([df["src_did"].to_numpy(), df["dst_did"].to_numpy()])))
    src_b = dids.get_indexer(df["src_did"].to_numpy()).astype(np.int32)
    dst_b = dids.get_indexer(df["dst_did"].to_numpy()).astype(np.int32)
    ts_b = df["t_rel"].to_numpy(dtype=np.float64)

    sys.path.insert(0, str(EXP_DIR))
    from pillar1_mainnet_capture_and_analyze import eval_real_token_flow_and_master, eval_stream_rg_and_invariance

    orig_b = eval_real_token_flow_and_master(ts_b, src_b, dst_b, deadline=120.0, p1=0.20, p2=0.05, n_seeds=240, rng_seed=401)
    perm = np.random.default_rng(402).permutation(len(ts_b))
    shuf_b = eval_real_token_flow_and_master(ts_b, src_b[perm], dst_b[perm], deadline=120.0, p1=0.20, p2=0.05, n_seeds=240, rng_seed=403)
    rg_b, inv_b = eval_stream_rg_and_invariance("Bluesky_Humans", ts_b, src_b, dst_b, [0.0, 1.0, 5.0, 15.0, 60.0, 180.0], ref_bin_sec=15.0)

    return {
        "system": "Bluesky_Jetstream",
        "n_events": int(len(df)),
        "n_humans": int(len(dids)),
        "n_queue_incoming_obs": int(len(df_q)),
        "matched_L2_5_spaced_reply_rate": matched_spaced_rate,
        "matched_L2_5_burst_reply_rate": matched_burst_rate,
        "matched_L2_5_fisher_p": float(p_matched) if not math.isnan(p_matched) else np.nan,
        "S_cone_minus_B_tree": math.log(shuf_b["K_cone"] / max(orig_b["K_cone"], 1e-9)) - math.log(orig_b["N2_unsat"] / max(shuf_b["N2_unsat"], 1e-9)),
        "pred_dln_N": math.log(shuf_b["N_master_p1"] / max(orig_b["N_master_p1"], 1e-9)),
        "obs_dln_N": math.log(shuf_b["N_replay_p1"] / max(orig_b["N_replay_p1"], 1e-9)),
        "S_psi1": math.log(shuf_b["kap_psi1"] / max(orig_b["kap_psi1"], 1e-9)),
        "S_psi2": math.log(shuf_b["kap_psi2"] / max(orig_b["kap_psi2"], 1e-9)),
        "rg_rows": rg_b,
        "inv_row": inv_b,
    }


def analyze_wikimedia(edits: list[tuple[float, str, int, str, str]]) -> dict[str, Any]:
    """Analyze live human vs bot Weibull clocks, repeat-article bursts, and Theorem 2 RG."""
    df = pd.DataFrame(edits, columns=["ts", "user", "is_bot", "title", "wiki"])
    df = df.sort_values("ts").reset_index(drop=True)
    df["t_rel"] = df["ts"] - float(df["ts"].iloc[0])

    # Prospective human vs bot clock shape kappa on active editors (>= 10 edits in 12 min)
    hum_k, bot_k = [], []
    for (u, ib), g in df.groupby(["user", "is_bot"]):
        if len(g) >= 10:
            dt = np.diff(g["t_rel"].to_numpy())
            dt = dt[dt > 0.05]
            if len(dt) >= 8:
                kh = float(np.clip(math.pi / (math.sqrt(6.0) * max(float(np.std(np.log(dt))), 1e-6)), 0.15, 5.0))
                if ib == 1:
                    bot_k.append(kh)
                else:
                    hum_k.append(kh)
    p_hb = float(mannwhitneyu(bot_k, hum_k, alternative="greater").pvalue) if (len(bot_k) >= 5 and len(hum_k) >= 5) else np.nan

    # User -> Article bipartite temporal stream for Theorem 1 saturation + Theorem 2 RG
    u_ids = pd.Index(df["user"].unique())
    t_ids = pd.Index(df["title"].unique())
    src_w = u_ids.get_indexer(df["user"].to_numpy()).astype(np.int32)
    dst_w = (len(u_ids) + t_ids.get_indexer(df["title"].to_numpy())).astype(np.int32)
    ts_w = df["t_rel"].to_numpy(dtype=np.float64)

    sys.path.insert(0, str(EXP_DIR))
    from pillar1_mainnet_capture_and_analyze import eval_real_token_flow_and_master, eval_stream_rg_and_invariance

    orig_w = eval_real_token_flow_and_master(ts_w, src_w, dst_w, deadline=120.0, p1=0.20, p2=0.05, n_seeds=220, rng_seed=501)
    perm = np.random.default_rng(502).permutation(len(ts_w))
    shuf_w = eval_real_token_flow_and_master(ts_w, src_w[perm], dst_w[perm], deadline=120.0, p1=0.20, p2=0.05, n_seeds=220, rng_seed=503)
    rg_w, inv_w = eval_stream_rg_and_invariance("Wikimedia_Live", ts_w, src_w, dst_w, [0.0, 1.0, 5.0, 15.0, 60.0, 180.0], ref_bin_sec=15.0)

    return {
        "system": "Wikimedia_SSE",
        "n_events": int(len(df)),
        "n_editors": int(len(u_ids)),
        "n_human_editors_ge10": len(hum_k),
        "n_bot_editors_ge10": len(bot_k),
        "median_kappa_human": float(np.median(hum_k)) if hum_k else np.nan,
        "median_kappa_bot": float(np.median(bot_k)) if bot_k else np.nan,
        "p_bot_gt_human": p_hb,
        "S_cone_minus_B_tree": math.log(shuf_w["K_cone"] / max(orig_w["K_cone"], 1e-9)) - math.log(orig_w["N2_unsat"] / max(shuf_w["N2_unsat"], 1e-9)),
        "pred_dln_N": math.log(shuf_w["N_master_p1"] / max(orig_w["N_master_p1"], 1e-9)),
        "obs_dln_N": math.log(shuf_w["N_replay_p1"] / max(orig_w["N_replay_p1"], 1e-9)),
        "S_psi1": math.log(shuf_w["kap_psi1"] / max(orig_w["kap_psi1"], 1e-9)),
        "S_psi2": math.log(shuf_w["kap_psi2"] / max(orig_w["kap_psi2"], 1e-9)),
        "rg_rows": rg_w,
        "inv_row": inv_w,
    }


def main() -> None:
    proto = json.loads((EXP_DIR / "preregistered_wild_protocol.json").read_text())
    dur = float(sys.argv[1]) if len(sys.argv) > 1 else float(proto["capture_duration_sec"])

    bgp_list: list[tuple[float, int, int, str, int]] = []
    bsky_list: list[tuple[float, str, str, str]] = []
    wiki_list: list[tuple[float, str, int, str, str]] = []

    t1 = threading.Thread(target=capture_ripe_bgp, args=(dur, bgp_list), daemon=True)
    t2 = threading.Thread(target=capture_bluesky, args=(dur, bsky_list), daemon=True)
    t3 = threading.Thread(target=capture_wikimedia, args=(dur, wiki_list), daemon=True)
    t1.start()
    t2.start()
    t3.start()
    t1.join()
    t2.join()
    t3.join()

    summaries = []
    rg_rows_all = []
    inv_rows_all = []

    if len(bgp_list) >= 200:
        r_bgp = analyze_bgp(bgp_list)
        rg_rows_all.extend(r_bgp.pop("rg_rows"))
        inv_rows_all.append(r_bgp.pop("inv_row"))
        summaries.append(r_bgp)

    if len(bsky_list) >= 200:
        r_bsky = analyze_bluesky(bsky_list)
        rg_rows_all.extend(r_bsky.pop("rg_rows"))
        inv_rows_all.append(r_bsky.pop("inv_row"))
        summaries.append(r_bsky)

    if len(wiki_list) >= 200:
        r_wiki = analyze_wikimedia(wiki_list)
        rg_rows_all.extend(r_wiki.pop("rg_rows"))
        inv_rows_all.append(r_wiki.pop("inv_row"))
        summaries.append(r_wiki)

    df_sum = pd.DataFrame(summaries)
    df_sum.to_csv(DATA_OUT / "wild_internet_human_summary.csv", index=False)
    pd.DataFrame(rg_rows_all).to_csv(DATA_OUT / "wild_internet_human_rg.csv", index=False)
    pd.DataFrame(inv_rows_all).to_csv(DATA_OUT / "wild_internet_human_invariance.csv", index=False)

    print("\n================ PILLAR 2: LIVE INTERNET & HUMAN STREAMS ================")
    print(df_sum.to_string(index=False))


if __name__ == "__main__":
    main()
