#!/usr/bin/env python3
"""Orchestrate and analyze the live 64-node real-socket Go P2P gossip & quorum testnet.

Launches 64 independent OS processes per run communicating over real Linux UDP4
sockets, collects nanosecond monotonic packet logs and live on-the-wire gossip /
2-confirmation quorum reach, and evaluates all zero-parameter Theorem 1 & 2
predictions without a single fitted constant.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Any

import numpy as np
import pandas as pd
from scipy.optimize import brentq
from scipy.stats import pearsonr, spearmanr

REPO_ROOT = Path(__file__).resolve().parents[2]
EXP_DIR = Path(__file__).resolve().parent
DATA_OUT = REPO_ROOT / "data"
SCRATCH_DIR = Path(
    os.environ.get(
        "LIVE_TESTNET_SCRATCH",
        str(REPO_ROOT / "output" / "live_testnet_logs"),
    )
)
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
BIN_PATH = SCRATCH_DIR / "p2p_node"


def compile_go_binary() -> None:
    src = EXP_DIR / "p2p_node.go"
    cmd = ["go", "build", "-o", str(BIN_PATH), str(src)]
    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    print(f"Compiled {BIN_PATH} cleanly.")
    if res.stderr:
        print(res.stderr)


def run_single_testnet(
    run_name: str,
    n_nodes: int,
    base_port: int,
    duration_sec: float,
    warmup_sec: float,
    cooldown_sec: float,
    wave_ms: float,
    kappa: float,
    mean_ms: float,
    q_churn: float,
    p1: float,
    p2: float,
    queue_cap: int,
    queue_win_ms: float,
    seed: int,
) -> Path:
    run_dir = SCRATCH_DIR / run_name
    if run_dir.exists():
        shutil.rmtree(run_dir)
    run_dir.mkdir(parents=True, exist_ok=True)

    # Shared future UnixNano epoch (+0.45 s) so all 64 OS processes start together
    epoch_ns = time.time_ns() + int(0.45 * 1e9)
    procs: list[subprocess.Popen] = []

    for nid in range(n_nodes):
        ev_path = run_dir / f"events_{nid:02d}.csv"
        sum_path = run_dir / f"summary_{nid:02d}.json"
        cmd = [
            str(BIN_PATH),
            "-mode=node",
            f"-id={nid}",
            f"-n={n_nodes}",
            f"-base-port={base_port}",
            f"-duration={duration_sec}",
            f"-kappa={kappa}",
            f"-mean-ms={mean_ms}",
            f"-q-churn={q_churn}",
            f"-p1={p1}",
            f"-p2={p2}",
            f"-queue-cap={queue_cap}",
            f"-queue-win-ms={queue_win_ms}",
            f"-seed={seed}",
            f"-epoch-ns={epoch_ns}",
            f"-out-events={ev_path}",
            f"-out-summary={sum_path}",
        ]
        procs.append(subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE))

    waves_path = run_dir / "waves.json"
    coord_cmd = [
        str(BIN_PATH),
        "-mode=coordinator",
        f"-n={n_nodes}",
        f"-base-port={base_port}",
        f"-duration={duration_sec}",
        f"-warmup={warmup_sec}",
        f"-cooldown={cooldown_sec}",
        f"-wave-ms={wave_ms}",
        f"-seed={seed}",
        f"-epoch-ns={epoch_ns}",
        f"-out-summary={waves_path}",
    ]
    coord = subprocess.Popen(coord_cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    coord.wait(timeout=duration_sec + 15.0)

    errs = []
    for p in procs:
        _, stderr = p.communicate(timeout=duration_sec + 15.0)
        if p.returncode != 0:
            errs.append(stderr.decode("utf-8", errors="ignore"))
    if errs:
        raise RuntimeError(f"Run {run_name} node errors: {errs[:2]}")
    return run_dir


def load_run_events_and_live_metrics(
    run_dir: Path, n_nodes: int, deadline_sec: float
) -> tuple[np.ndarray, np.ndarray, np.ndarray, dict[str, Any]]:
    """Load merged nanosecond-sorted UDP packet stream and live on-the-wire metrics."""
    ts_list, src_list, dst_list = [], [], []
    summaries = []
    for nid in range(n_nodes):
        ev_p = run_dir / f"events_{nid:02d}.csv"
        if ev_p.exists() and ev_p.stat().st_size > 0:
            arr = np.loadtxt(ev_p, delimiter=",", dtype=np.int64)
            if arr.ndim == 1 and arr.size == 3:
                arr = arr.reshape(1, 3)
            if arr.size > 0:
                ts_list.append(arr[:, 0])
                src_list.append(arr[:, 1])
                dst_list.append(arr[:, 2])
        sum_p = run_dir / f"summary_{nid:02d}.json"
        if sum_p.exists():
            summaries.append(json.loads(sum_p.read_text()))

    ts_ns = np.concatenate(ts_list)
    src = np.concatenate(src_list).astype(np.int32)
    dst = np.concatenate(dst_list).astype(np.int32)
    order = np.argsort(ts_ns, kind="mergesort")
    ts_sec = ts_ns[order].astype(np.float64) * 1e-9
    src = src[order]
    dst = dst[order]

    # Aggregate real socket packet stats & bounded queue stats
    tot_sent = sum(s["sent_packets"] for s in summaries)
    tot_recv = sum(s["recv_packets"] for s in summaries)
    q_off = sum(s["queue_offered"] for s in summaries)
    q_srv = sum(s["queue_served"] for s in summaries)
    q_drp = sum(s["queue_dropped"] for s in summaries)

    # Evaluate live on-the-wire gossip reach and 2-hit quorum reach within deadline_sec
    waves = json.loads((run_dir / "waves.json").read_text())
    sum_by_id = {int(s["node_id"]): s for s in summaries}
    d_ns = int(deadline_sec * 1e9)

    gossip_active_reaches = []
    gossip_inject_reaches = []
    quorum_direct_reaches = []
    quorum_multi_reaches = []

    for w in waves:
        wid = str(w["wave_id"])
        origin = int(w["origin_id"])
        t_inj = int(w["inject_ns"])
        # Active-entry clock: exact monotonic ns when origin actually first transmitted this wave on UDP
        t_tx0 = sum_by_id.get(origin, {}).get("origin_first_tx_ns", {}).get(wid, None)

        g_inj_cnt = 0
        g_act_cnt = 0
        q_dir_cnt = 0
        q_mul_cnt = 0
        pair_key = f"{wid}:{origin}"
        for s in summaries:
            gr = s["gossip_reached_ns"].get(wid, None)
            if gr is not None and gr <= t_inj + d_ns:
                g_inj_cnt += 1
            if t_tx0 is not None and gr is not None and gr <= t_tx0 + d_ns:
                g_act_cnt += 1
            qd = s.get("quorum_pair_ns", {}).get(pair_key, None)
            if t_tx0 is not None and qd is not None and qd <= t_tx0 + d_ns:
                q_dir_cnt += 1
            qm = s["quorum_reached_ns"].get(wid, None)
            if t_tx0 is not None and qm is not None and qm <= t_tx0 + d_ns:
                q_mul_cnt += 1

        gossip_inject_reaches.append(max(1, g_inj_cnt))
        if t_tx0 is not None:
            gossip_active_reaches.append(max(1, g_act_cnt))
            quorum_direct_reaches.append(q_dir_cnt)  # exact 1-hop direct 2-hit peers from origin
            quorum_multi_reaches.append(max(1, q_mul_cnt))

    live_stats = {
        "n_events": int(len(ts_sec)),
        "tot_sent": int(tot_sent),
        "tot_recv": int(tot_recv),
        "udp_delivery_rate": float(tot_recv / max(tot_sent, 1)),
        "queue_offered": int(q_off),
        "queue_served": int(q_srv),
        "queue_drop_rate": float(q_drp / max(q_off, 1)),
        "queue_throughput_ratio": float(q_srv / max(q_off, 1)),
        "n_waves": len(waves),
        "n_active_waves": len(gossip_active_reaches),
        "live_gossip_reach_active": float(np.mean(gossip_active_reaches)) if gossip_active_reaches else np.nan,
        "live_gossip_reach_inject": float(np.mean(gossip_inject_reaches)) if gossip_inject_reaches else np.nan,
        "live_quorum_direct_active": float(np.mean(quorum_direct_reaches)) if quorum_direct_reaches else np.nan,
        "live_quorum_multi_active": float(np.mean(quorum_multi_reaches)) if quorum_multi_reaches else np.nan,
    }
    return ts_sec, src, dst, live_stats


def weibull_kappa_from_cv(cv: float) -> float:
    """Invert exact Weibull CV^2 = Gamma(1 + 2/k) / Gamma(1 + 1/k)^2 - 1 (immune to us floor jitter)."""
    target = cv * cv + 1.0

    def f(k: float) -> float:
        return math.gamma(1.0 + 2.0 / k) / (math.gamma(1.0 + 1.0 / k) ** 2) - target

    if f(0.25) < 0:
        return 0.25
    if f(4.0) > 0:
        return 4.0
    return float(brentq(f, 0.25, 4.0))


def measure_empirical_mean_node_iet(ts: np.ndarray, src: np.ndarray, n_nodes: int) -> tuple[float, float, float]:
    """Return empirical mean positive outgoing IET (mu), CV-inverted Weibull kappa, and burstiness B."""
    gaps = []
    for u in range(n_nodes):
        tu = ts[src == u]
        if len(tu) >= 3:
            dt = np.diff(tu)
            dt = dt[dt > 0]
            if len(dt):
                gaps.append(dt)
    all_g = np.concatenate(gaps)
    mu = float(np.mean(all_g))
    sd = float(np.std(all_g))
    cv = sd / max(mu, 1e-9)
    burst_b = (sd - mu) / max(sd + mu, 1e-9)
    kappa_hat = weibull_kappa_from_cv(cv)
    return mu, kappa_hat, burst_b


def eval_directed_two_step_and_replay(
    ts: np.ndarray,
    src: np.ndarray,
    dst: np.ndarray,
    n_nodes: int,
    deadline: float,
    p1: float,
    p2: float,
    n_seeds: int = 240,
    rng_seed: int = 123,
) -> dict[str, float]:
    """Evaluate exact zero-parameter Theorem 1 sweep (Eqs. 1-4) and directed cascade replay."""
    rng = np.random.default_rng(rng_seed)
    t_min, t_max = float(ts[0]), float(ts[-1])
    # Restrict seed starts cleanly inside steady-state interior [t_min+1.0, t_max - deadline - 0.5]
    valid_mask = (ts >= t_min + 1.0) & (ts <= t_max - deadline - 0.5)
    valid_idx = np.flatnonzero(valid_mask)
    if len(valid_idx) < 20:
        valid_idx = np.flatnonzero(ts <= t_max - deadline)
    pick_idx = rng.choice(valid_idx, size=min(n_seeds, len(valid_idx)), replace=False)

    g1_list, g2_net_list, g2_tree_list, m1_list = [], [], [], []
    psi1_sum_list, psi2_sum_list, n_master_list = [], [], []
    replay_gossip_list, replay_quorum_direct_list = [], []
    dist_pairs_list = []

    for idx0 in pick_idx:
        t0 = ts[idx0]
        i0 = int(src[idx0])
        end_idx = int(np.searchsorted(ts, t0 + deadline, side="right"))

        # Exact directed two-step sweep (Eq. 3) + partner multiplicity counts c_{i0, j}
        u1 = np.zeros(n_nodes, dtype=np.float64)
        pi2 = np.ones(n_nodes, dtype=np.float64)
        c_dir = np.zeros(n_nodes, dtype=np.int32)
        m1 = 0
        g2_tree = 0.0

        # Also exact Monte Carlo single-hit cascade replay + 1-hop 2-hit quorum replay on same window
        inf_g = np.zeros(n_nodes, dtype=np.bool_)
        inf_g[i0] = True
        q_cnt = np.zeros(n_nodes, dtype=np.int32)

        for e in range(idx0, end_idx):
            u = int(src[e])
            v = int(dst[e])
            if u == v:
                continue
            # Two-step sweep update BEFORE updating u1 (strict causal order t1 < t2)
            if u != i0 and v != i0:
                u1_u = u1[u]
                if u1_u > 0.0:
                    pu = p1 * u1_u
                    pi2[v] *= (1.0 - pu)
                    g2_tree += pu
            if u == i0:
                m1 += 1
                c_dir[v] += 1
                u1[v] = 1.0 - (1.0 - u1[v]) * (1.0 - p1)
                if rng.random() < p2:
                    q_cnt[v] += 1
            # Single-hit cascade replay
            if inf_g[u] and not inf_g[v]:
                if rng.random() < p1:
                    inf_g[v] = True

        g1 = float(np.sum(u1))
        g2_net = float(np.sum((1.0 - u1) * (1.0 - pi2)) - (1.0 - u1[i0]) * (1.0 - pi2[i0]))
        g2_net = max(0.0, g2_net)
        r2 = min(g2_net / max(g1, 1e-9), 4.0)
        m_tot = g1 + g2_net * (1.0 + r2)
        n_master = 1.0 + (n_nodes - 1.0) * (1.0 - math.exp(-m_tot / (n_nodes - 1.0)))

        # Exact Psi_1 and Psi_2 yields from partner multiplicities c_dir
        pos_c = c_dir[c_dir > 0]
        if len(pos_c) > 0:
            psi1_y = float(np.sum(1.0 - np.power(1.0 - p1, pos_c)))
            psi2_y = float(np.sum(1.0 - np.power(1.0 - p2, pos_c) - pos_c * p2 * np.power(1.0 - p2, pos_c - 1)))
        else:
            psi1_y, psi2_y = 0.0, 0.0

        g1_list.append(g1)
        g2_net_list.append(g2_net)
        g2_tree_list.append(g2_tree)
        m1_list.append(m1)
        psi1_sum_list.append(psi1_y)
        psi2_sum_list.append(psi2_y)
        n_master_list.append(n_master)
        replay_gossip_list.append(float(np.sum(inf_g)))
        replay_quorum_direct_list.append(float(np.sum(q_cnt >= 2)))
        dist_pairs_list.append(int(len(pos_c)))

    E_m1 = float(np.mean(m1_list))
    E_g1 = float(np.mean(g1_list))
    E_g2_net = float(np.mean(g2_net_list))
    E_g2_tree = float(np.mean(g2_tree_list))
    N2_net = 1.0 + E_g1 + E_g2_net
    N2_unsat = 1.0 + p1 * E_m1 + E_g2_tree
    K_cone = N2_net / max(N2_unsat, 1e-9)
    kap_psi1 = float(np.mean(psi1_sum_list)) / max(p1 * E_m1, 1e-9)
    kap_psi2 = float(np.mean(psi2_sum_list)) / max((p2 * p2) * E_m1, 1e-9)

    return {
        "E_M1": E_m1,
        "E_dist_pairs": float(np.mean(dist_pairs_list)),
        "distinct_pair_ratio": float(np.mean(dist_pairs_list)) / max(E_m1, 1e-9),
        "E_G1": E_g1,
        "E_G2_net": E_g2_net,
        "N2_net": N2_net,
        "N2_unsat": N2_unsat,
        "K_cone": K_cone,
        "kap_psi1": kap_psi1,
        "inv_kap_sat": 1.0 / max(kap_psi1, 1e-9),
        "kap_psi2": kap_psi2,
        "E_psi2_yield": float(np.mean(psi2_sum_list)),
        "N_master": float(np.mean(n_master_list)),
        "N_replay": float(np.mean(replay_gossip_list)),
        "Q_direct_replay": float(np.mean(replay_quorum_direct_list)),
    }


def eval_coarsening_rg_and_invariance(
    ts: np.ndarray, src: np.ndarray, dst: np.ndarray, n_nodes: int, mu_emp: float
) -> tuple[list[dict[str, Any]], dict[str, float]]:
    """Test Theorem 2 (AM-GM coarsening contraction) & Section S1 invariance on live UDP packets."""
    # Compute empirical node Weibull hazard shape kappa_i and mean rate lam_i on native stream
    kappa_node = np.ones(n_nodes)
    lam_node = np.ones(n_nodes)
    for u in range(n_nodes):
        tu = ts[src == u]
        if len(tu) >= 15:
            dt = np.diff(tu)
            dt = dt[dt > 0]
            if len(dt) >= 10:
                m_u, s_u = float(np.mean(dt)), float(np.std(dt))
                k_hat = float(np.clip(weibull_kappa_from_cv(s_u / max(m_u, 1e-9)), 0.30, 3.0))
                kappa_node[u] = k_hat
                lam_node[u] = m_u / math.gamma(1.0 + 1.0 / k_hat)

    # Evaluate within-order (k=2) multiplicative vs additive log-likelihood score S(Delta)
    # across bin widths Delta from native (0) to 500 ms (matching Theorem 2(2)-(3))
    deltas_ms = [0.0, 1.0, 3.0, 10.0, 30.0, 100.0, 300.0, 1000.0]
    rg_rows = []

    # Precompute static edge weights w_{uv}
    edge_codes = src.astype(np.int64) * n_nodes + dst.astype(np.int64)
    uniq_e, cnt_e = np.unique(edge_codes, return_counts=True)
    w_map = dict(zip(uniq_e.tolist(), cnt_e.astype(np.float64).tolist()))
    # Candidate pool of active edges (top 400 edges or all active)
    cand_u = (uniq_e // n_nodes).astype(np.int32)
    cand_v = (uniq_e % n_nodes).astype(np.int32)
    cand_w = cnt_e.astype(np.float64)

    for d_ms in deltas_ms:
        if d_ms == 0.0:
            t_b, s_b, d_b = ts, src, dst
        else:
            d_s = d_ms / 1000.0
            b_idx = np.floor((ts - ts[0]) / d_s).astype(np.int64)
            # Deduplicate repeated (bin, src, dst) via concave min(c, 1) clipping
            keys = (b_idx * (n_nodes * n_nodes)) + edge_codes
            _, first_pos = np.unique(keys, return_index=True)
            first_pos.sort()
            t_b = b_idx[first_pos].astype(np.float64) * d_s + ts[0]
            s_b = src[first_pos]
            d_b = dst[first_pos]

        # Score within-order k=2 conditional choice likelihood over interior subsample of 2,500 events
        last_seen = np.full(n_nodes, -1.0, dtype=np.float64)
        n_ev = len(t_b)
        step = max(1, n_ev // 3000)
        ll_diffs = []
        floor_age = max(d_ms / 1000.0, 0.0002)
        for e in range(n_ev):
            te = t_b[e]
            u = int(s_b[e])
            v = int(d_b[e])
            if e > n_ev // 8 and (e % step == 0) and last_seen[u] >= 0 and last_seen[v] >= 0:
                ages = np.maximum(te - last_seen, floor_age)
                # Weibull hazard h_i(a_i) = (k/lam) * (a/lam)^(k-1), bin-smoothed via floor_age
                h_all = (kappa_node / np.maximum(lam_node, 1e-6)) * np.power(
                    ages / np.maximum(lam_node, 1e-6), kappa_node - 1.0
                )
                h_all = np.clip(h_all, 1e-4, 1e4)
                # Evaluate candidate normalization on observed edges
                hu = h_all[cand_u]
                hv = h_all[cand_v]
                z_prod = float(np.sum(cand_w * hu * hv))
                z_add = float(np.sum(cand_w * 0.5 * (hu + hv)))
                w_uv = w_map.get(u * n_nodes + v, 1.0)
                p_prod = (w_uv * h_all[u] * h_all[v]) / max(z_prod, 1e-12)
                p_add = (w_uv * 0.5 * (h_all[u] + h_all[v])) / max(z_add, 1e-12)
                ll_diffs.append(math.log(max(p_prod, 1e-15) / max(p_add, 1e-15)))
            last_seen[u] = te
            last_seen[v] = te

        rg_rows.append(
            {
                "delta_ms": d_ms,
                "delta_over_mu": d_ms / max(mu_emp * 1000.0, 1e-6),
                "S_score": float(np.mean(ll_diffs)) if ll_diffs else 0.0,
                "n_events_binned": int(n_ev),
            }
        )

    # Also compute live invariance check (native vs Delta = 2*mu_emp): F1, F2, F3 vs I1, I2, I4, I5, I6
    def quick_feats(t_arr, s_arr, d_arr):
        dt = np.diff(t_arr)
        f_sim = float(np.mean(dt == 0))
        pos = dt[dt > 0]
        if len(pos) > 5:
            m_p, s_p = float(np.mean(pos)), float(np.std(pos))
            b_val = (s_p - m_p) / max(s_p + m_p, 1e-9)
            sd_l = float(np.std(np.log(np.maximum(pos, 1e-9))))
            k_val = float(math.pi / (math.sqrt(6.0) * max(sd_l, 1e-6)))
        else:
            b_val, k_val = 0.0, 1.0
        # I1 macro modulation (20 bins)
        edges = np.linspace(t_arr[0], t_arr[-1] + 1e-9, 21)
        cnts, _ = np.histogram(t_arr, bins=edges)
        i1 = float(np.std(cnts) / max(np.mean(cnts), 1e-9))
        # I2 participation entropy & I4 hub dominance
        deg = np.bincount(np.concatenate([s_arr, d_arr]), minlength=n_nodes).astype(np.float64)
        q = deg[deg > 0] / np.sum(deg)
        i2 = float(-np.sum(q * np.log(q)) / math.log(n_nodes))
        i4 = float(math.log(np.max(deg) / max(np.mean(deg), 1e-9)))
        # I5 split-half tie recurrence & I6 neighborhood breadth
        mid = 0.5 * (t_arr[0] + t_arr[-1])
        m1_h = t_arr < mid
        e1 = set((s_arr[m1_h].astype(np.int64) * n_nodes + d_arr[m1_h].astype(np.int64)).tolist())
        e2 = set((s_arr[~m1_h].astype(np.int64) * n_nodes + d_arr[~m1_h].astype(np.int64)).tolist())
        i5 = float(len(e1 & e2) / max(len(e2), 1))
        all_e = e1 | e2
        i6 = float(len(all_e) / (n_nodes * (n_nodes - 1)))
        return {
            "F1_sim": f_sim, "F2_B": b_val, "F3_kappa": k_val,
            "I1_mod": i1, "I2_ent": i2, "I4_hub": i4, "I5_rec": i5, "I6_brd": i6,
        }

    f_nat = quick_feats(ts, src, dst)
    d2_s = 2.0 * mu_emp
    b2 = np.floor((ts - ts[0]) / d2_s).astype(np.int64)
    _, fp2 = np.unique(b2 * (n_nodes * n_nodes) + edge_codes, return_index=True)
    fp2.sort()
    f_bin = quick_feats(b2[fp2].astype(np.float64) * d2_s + ts[0], src[fp2], dst[fp2])
    inv_pair = {f"nat_{k}": v for k, v in f_nat.items()}
    inv_pair.update({f"bin2mu_{k}": v for k, v in f_bin.items()})
    return rg_rows, inv_pair


def analyze_run(meta: dict[str, Any], run_dir: Path, cfg: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    n_nodes = cfg["n_nodes"]
    p1 = cfg["p1_gossip"]
    p2 = cfg["p2_quorum"]
    # Frozen physical deadline D0 = 10 * baseline_mean_ms = 150 ms
    d0_sec = (cfg["eval_deadline_mult"] * cfg["baseline_mean_ms"]) / 1000.0

    ts, src, dst, live_stats = load_run_events_and_live_metrics(run_dir, n_nodes, d0_sec)
    mu_emp, kappa_emp, burst_b_emp = measure_empirical_mean_node_iet(ts, src, n_nodes)
    d_intr_sec = cfg["eval_deadline_mult"] * mu_emp

    # Evaluate native stream at frozen D0 and at intrinsic D_intr
    orig_d0 = eval_directed_two_step_and_replay(ts, src, dst, n_nodes, d0_sec, p1, p2, n_seeds=240, rng_seed=meta["seed"])
    orig_intr = (
        orig_d0
        if abs(d_intr_sec - d0_sec) / d0_sec < 0.04
        else eval_directed_two_step_and_replay(ts, src, dst, n_nodes, d_intr_sec, p1, p2, n_seeds=240, rng_seed=meta["seed"] + 1)
    )

    # Global timestamp-permuted reference stream (shuf: preserves exact (src, dst) edge multiset & times)
    rng_sh = np.random.default_rng(meta["seed"] + 555)
    perm = rng_sh.permutation(len(ts))
    shuf_intr = eval_directed_two_step_and_replay(
        ts, src[perm], dst[perm], n_nodes, d_intr_sec, p1, p2, n_seeds=240, rng_seed=meta["seed"] + 2
    )

    S_cone = math.log(max(shuf_intr["K_cone"], 1e-9) / max(orig_intr["K_cone"], 1e-9))
    B_tree = math.log(max(orig_intr["N2_unsat"], 1e-9) / max(shuf_intr["N2_unsat"], 1e-9))
    pred_dln_N = math.log(max(shuf_intr["N_master"], 1e-9) / max(orig_intr["N_master"], 1e-9))
    obs_dln_N_replay = math.log(max(shuf_intr["N_replay"], 1e-9) / max(orig_intr["N_replay"], 1e-9))
    obs_dln_N_live = math.log(max(shuf_intr["N_replay"], 1e-9) / max(live_stats["live_gossip_reach_active"], 1e-9))
    S_psi1 = math.log(max(shuf_intr["kap_psi1"], 1e-9) / max(orig_intr["kap_psi1"], 1e-9))
    S_psi2 = math.log(max(shuf_intr["kap_psi2"], 1e-9) / max(orig_intr["kap_psi2"], 1e-9))

    # Run RG & invariance check on grid runs (and smoke runs)
    rg_rows = []
    inv_pair = {}
    if (meta["suite"] == "grid" and meta["rep"] == 0) or meta["suite"] == "smoke":
        rg_rows, inv_pair = eval_coarsening_rg_and_invariance(ts, src, dst, n_nodes, mu_emp)
        for rr in rg_rows:
            rr.update({"run_name": meta["run_name"], "kappa": meta["kappa"], "q_churn": meta["q_churn"]})

    row = {
        **meta,
        "mu_emp_ms": mu_emp * 1000.0,
        "kappa_emp": kappa_emp,
        "burst_b_emp": burst_b_emp,
        **live_stats,
        "D0_E_M1": orig_d0["E_M1"],
        "D0_dist_pairs": orig_d0["E_dist_pairs"],
        "D0_distinct_pair_ratio": orig_d0["distinct_pair_ratio"],
        "D0_K_cone": orig_d0["K_cone"],
        "D0_N2_unsat": orig_d0["N2_unsat"],
        "D0_kap_psi1": orig_d0["kap_psi1"],
        "D0_inv_kap_sat": orig_d0["inv_kap_sat"],
        "D0_kap_psi2": orig_d0["kap_psi2"],
        "D0_E_psi2_yield": orig_d0["E_psi2_yield"],
        "D0_N_master": orig_d0["N_master"],
        "D0_N_replay": orig_d0["N_replay"],
        "D0_Q_direct_replay": orig_d0["Q_direct_replay"],
        "intr_S_cone": S_cone,
        "intr_B_tree": B_tree,
        "intr_S_minus_B": S_cone - B_tree,
        "intr_pred_dln_N": pred_dln_N,
        "intr_obs_dln_N_replay": obs_dln_N_replay,
        "intr_obs_dln_N_live": obs_dln_N_live,
        "intr_S_psi1": S_psi1,
        "intr_S_psi2": S_psi2,
        **inv_pair,
    }
    # Clean raw per-node CSVs after extracting summary to keep scratch compact
    shutil.rmtree(run_dir, ignore_errors=True)
    return row, rg_rows


def main() -> None:
    smoke = "--smoke" in sys.argv
    proto = json.loads((EXP_DIR / "preregistered_protocol.json").read_text())
    cfg = proto["network_config"]

    compile_go_binary()

    jobs: list[dict[str, Any]] = []
    seed_ctr = 1000

    if smoke:
        jobs.extend([
            {"suite": "smoke", "arm_id": "P0_base", "run_name": "smoke_P0", "kappa": 0.55, "q_churn": 0.08, "mean_ms": 15.0, "rep": 0, "seed": 42},
            {"suite": "smoke", "arm_id": "P4_rev1", "run_name": "smoke_P4", "kappa": 0.45, "q_churn": 0.01, "mean_ms": 9.4, "rep": 0, "seed": 43},
            {"suite": "smoke", "arm_id": "P5_rev2", "run_name": "smoke_P5", "kappa": 0.55, "q_churn": 0.95, "mean_ms": 23.0, "rep": 0, "seed": 44},
            {"suite": "smoke", "arm_id": "P7_flood", "run_name": "smoke_P7", "kappa": 0.45, "q_churn": 0.01, "mean_ms": 2.0, "rep": 0, "seed": 45},
            {"suite": "smoke", "arm_id": "Pois_k1", "run_name": "smoke_k1", "kappa": 1.00, "q_churn": 0.08, "mean_ms": 15.0, "rep": 0, "seed": 46},
        ])
        duration_ov = 4.5
    else:
        duration_ov = float(cfg["run_duration_sec"])
        # 5x5 orthogonal phase diagram grid x 3 replicates = 75 live 64-process runs
        for k_val in proto["phase_diagram_grid"]["kappa_values"]:
            for q_val in proto["phase_diagram_grid"]["q_churn_values"]:
                for rep in range(proto["phase_diagram_grid"]["replicates"]):
                    seed_ctr += 1
                    jobs.append(
                        {
                            "suite": "grid",
                            "arm_id": f"grid_k{k_val:.2f}_q{q_val:.2f}",
                            "run_name": f"grid_k{k_val:.2f}_q{q_val:.2f}_r{rep}",
                            "kappa": float(k_val),
                            "q_churn": float(q_val),
                            "mean_ms": float(cfg["baseline_mean_ms"]),
                            "rep": rep,
                            "seed": seed_ctr,
                        }
                    )
        # 9 causal perturbation arms x 3 replicates = 27 live 64-process runs
        for arm in proto["causal_perturbation_arms"]:
            for rep in range(arm["replicates"]):
                seed_ctr += 1
                jobs.append(
                    {
                        "suite": "perturb",
                        "arm_id": arm["arm_id"],
                        "run_name": f"{arm['arm_id']}_r{rep}",
                        "kappa": float(arm["kappa"]),
                        "q_churn": float(arm["q_churn"]),
                        "mean_ms": float(arm["mean_ms"]),
                        "rep": rep,
                        "seed": seed_ctr,
                    }
                )

    print(f"Launching {len(jobs)} live 64-process real-socket UDP testnet runs (duration={duration_ov}s)...")
    t_start = time.time()

    # Use 4 isolated UDP port blocks (20000, 21000, 22000, 23000) in parallel across 64 cores
    port_blocks = [20000, 21000, 22000, 23000]
    results: list[dict[str, Any]] = []
    all_rg_rows: list[dict[str, Any]] = []

    def worker(slot_idx: int, batch_jobs: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        base_port = port_blocks[slot_idx]
        out_r, out_rg = [], []
        for meta in batch_jobs:
            rdir = run_single_testnet(
                run_name=meta["run_name"],
                n_nodes=cfg["n_nodes"],
                base_port=base_port,
                duration_sec=duration_ov,
                warmup_sec=min(1.5, duration_ov * 0.2),
                cooldown_sec=min(1.2, duration_ov * 0.2),
                wave_ms=cfg["wave_interval_ms"],
                kappa=meta["kappa"],
                mean_ms=meta["mean_ms"],
                q_churn=meta["q_churn"],
                p1=cfg["p1_gossip"],
                p2=cfg["p2_quorum"],
                queue_cap=cfg["queue_cap_K"],
                queue_win_ms=cfg["queue_window_ms"],
                seed=meta["seed"],
            )
            row, rg_r = analyze_run(meta, rdir, cfg)
            out_r.append(row)
            out_rg.extend(rg_r)
            print(
                f"[slot {slot_idx}] {meta['run_name']}: pkts={row['n_events']}, "
                f"deliv={row['udp_delivery_rate']:.4f}, live_N={row['live_gossip_reach_active']:.2f}, "
                f"master_N={row['D0_N_master']:.2f}, S-B={row['intr_S_minus_B']:+.3f}, "
                f"obs_dln={row['intr_obs_dln_N_replay']:+.3f}",
                flush=True,
            )
        return out_r, out_rg

    n_workers = min(4, len(jobs))
    buckets = [jobs[i::n_workers] for i in range(n_workers)]
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(worker, i, buckets[i]) for i in range(n_workers)]
        for fut in as_completed(futs):
            r_part, rg_part = fut.result()
            results.extend(r_part)
            all_rg_rows.extend(rg_part)

    elapsed = time.time() - t_start
    print(f"\nCompleted {len(results)} live runs in {elapsed:.1f} s.")

    df = pd.DataFrame(results).sort_values(["suite", "arm_id", "rep"]).reset_index(drop=True)
    if smoke:
        print(df[["run_name", "n_events", "udp_delivery_rate", "mu_emp_ms", "kappa_emp", "burst_b_emp",
                  "live_gossip_reach_active", "D0_N_master", "D0_N_replay", "live_quorum_direct_active",
                  "D0_kap_psi1", "D0_kap_psi2", "queue_drop_rate", "intr_S_minus_B", "intr_obs_dln_N_replay"]].to_string(index=False))
        if all_rg_rows:
            rg_df = pd.DataFrame(all_rg_rows)
            print("\nSmoke RG curves S_score(Delta):")
            print(rg_df.pivot(index="run_name", columns="delta_ms", values="S_score").round(4).to_string())
        return

    # Save full run-level results & RG curves into data/
    df.to_csv(DATA_OUT / "live_testnet_runs.csv", index=False)
    if all_rg_rows:
        pd.DataFrame(all_rg_rows).to_csv(DATA_OUT / "live_testnet_rg_curves.csv", index=False)

    # Summarize 25-cell phase diagram grid
    grid_df = df[df["suite"] == "grid"].copy()
    grid_agg = grid_df.groupby(["kappa", "q_churn"], as_index=False).agg(
        n_events=("n_events", "mean"),
        udp_delivery=("udp_delivery_rate", "mean"),
        kappa_emp=("kappa_emp", "mean"),
        live_gossip_N=("live_gossip_reach_active", "mean"),
        live_gossip_N_sd=("live_gossip_reach_active", "std"),
        live_quorum_dir=("live_quorum_direct_active", "mean"),
        D0_N_master=("D0_N_master", "mean"),
        D0_N_replay=("D0_N_replay", "mean"),
        D0_kap_psi1=("D0_kap_psi1", "mean"),
        D0_kap_psi2=("D0_kap_psi2", "mean"),
        queue_drop_rate=("queue_drop_rate", "mean"),
        S_cone=("intr_S_cone", "mean"),
        B_tree=("intr_B_tree", "mean"),
        S_minus_B=("intr_S_minus_B", "mean"),
        pred_dln_N=("intr_pred_dln_N", "mean"),
        obs_dln_N_replay=("intr_obs_dln_N_replay", "mean"),
        obs_dln_N_live=("intr_obs_dln_N_live", "mean"),
        S_psi1=("intr_S_psi1", "mean"),
        S_psi2=("intr_S_psi2", "mean"),
    )
    grid_agg.to_csv(DATA_OUT / "live_testnet_grid_summary.csv", index=False)

    # Summarize causal perturbation contrasts relative to P0_baseline at frozen D0 = 150 ms
    pert_df = df[df["suite"] == "perturb"].copy()
    base = pert_df[pert_df["arm_id"] == "P0_baseline"]
    b_live = float(base["live_gossip_reach_active"].mean())
    b_rep = float(base["D0_N_replay"].mean())
    b_mst = float(base["D0_N_master"].mean())
    b_m1 = float(base["D0_E_M1"].mean())
    b_k1 = float(base["D0_kap_psi1"].mean())
    b_k2 = float(base["D0_kap_psi2"].mean())
    b_qd = float(base["live_quorum_direct_active"].mean())
    b_scone = float(base["intr_S_cone"].mean())
    b_btree = float(base["intr_B_tree"].mean())

    pert_rows = []
    for arm_id, g in pert_df.groupby("arm_id"):
        if arm_id == "P0_baseline":
            continue
        p_live = float(g["live_gossip_reach_active"].mean())
        p_rep = float(g["D0_N_replay"].mean())
        p_mst = float(g["D0_N_master"].mean())
        p_m1 = float(g["D0_E_M1"].mean())
        p_k1 = float(g["D0_kap_psi1"].mean())
        p_k2 = float(g["D0_kap_psi2"].mean())
        p_qd = float(g["live_quorum_direct_active"].mean())
        pert_rows.append(
            {
                "arm_id": arm_id,
                "kappa": float(g["kappa"].iloc[0]),
                "q_churn": float(g["q_churn"].iloc[0]),
                "mean_ms": float(g["mean_ms"].iloc[0]),
                "inv_kap_sat": float(g["D0_inv_kap_sat"].mean()),
                "naive_dln_N": math.log((1.0 + p_m1) / (1.0 + b_m1)),
                "pred_dln_N_master": math.log(p_mst / b_mst),
                "obs_dln_N_live": math.log(p_live / b_live),
                "obs_dln_N_replay": math.log(p_rep / b_rep),
                "d_ln_kap_psi1": math.log(p_k1 / b_k1),
                "d_ln_kap_psi2": math.log(p_k2 / b_k2),
                "obs_dln_quorum_live": math.log((p_qd + 0.05) / (b_qd + 0.05)),
                "d_S_cone": float(g["intr_S_cone"].mean()) - b_scone,
                "d_B_tree": float(g["intr_B_tree"].mean()) - b_btree,
            }
        )
    pert_summary = pd.DataFrame(pert_rows)
    pert_summary.to_csv(DATA_OUT / "live_testnet_perturbation_summary.csv", index=False)

    # Print key headline verification statistics!
    r_grid_rep, p_grid_rep = pearsonr(grid_agg["pred_dln_N"], grid_agg["obs_dln_N_replay"])
    rho_grid_rep, _ = spearmanr(grid_agg["pred_dln_N"], grid_agg["obs_dln_N_replay"])
    r_grid_live_abs, p_grid_live_abs = pearsonr(grid_agg["D0_N_master"], grid_agg["live_gossip_N"])
    r_grid_live_dln, _ = pearsonr(grid_agg["pred_dln_N"], grid_agg["obs_dln_N_live"])
    r_pert_mst, p_pert_mst = pearsonr(pert_summary["pred_dln_N_master"], pert_summary["obs_dln_N_live"])
    r_pert_naive, p_pert_naive = pearsonr(pert_summary["naive_dln_N"], pert_summary["obs_dln_N_live"])

    print("\n================ HEADLINE LIVE TESTNET VERIFICATION ================")
    print(f"Total real UDP packets logged: {df['n_events'].sum():,} (min delivery={df['udp_delivery_rate'].min():.5f})")
    print(f"Grid (25 cells) zero-param dln N vs replay: r={r_grid_rep:.4f} (p={p_grid_rep:.2e}), rho={rho_grid_rep:.4f}")
    print(f"Grid (25 cells) zero-param dln N vs live:   r={r_grid_live_dln:.4f}")
    print(f"Grid (25 cells) N_master vs LIVE UDP reach: r={r_grid_live_abs:.4f} (p={p_grid_live_abs:.2e})")
    print(f"Perturbations (8 arms) Master vs LIVE UDP:  r={r_pert_mst:.4f} (p={p_pert_mst:.2e}) vs Naive r={r_pert_naive:.4f} (p={p_pert_naive:.2e})")
    print("\nPerturbation arms table:")
    print(pert_summary[["arm_id", "naive_dln_N", "pred_dln_N_master", "obs_dln_N_live", "obs_dln_N_replay", "d_ln_kap_psi1", "d_ln_kap_psi2", "obs_dln_quorum_live", "inv_kap_sat"]].to_string(index=False))

    # Print H4 queue drop curve across kappa and live coarse-graining invariance
    print("\nH4 Queue drop rate across kappa (averaged across q_churn):")
    print(grid_agg.groupby("kappa")[["kappa_emp", "queue_drop_rate", "S_minus_B", "obs_dln_N_replay"]].mean().round(4).to_string())
    inv_df = df[(df["suite"] == "grid") & (df["rep"] == 0)].copy()
    if "nat_F1_sim" in inv_df.columns:
        print("\nH4 Live hardware coarse-graining invariance (Delta = 2*mu across 25 grid runs):")
        for feat in ["F1_sim", "F2_B", "F3_kappa", "I1_mod", "I2_ent", "I4_hub", "I5_rec", "I6_brd"]:
            x0 = inv_df[f"nat_{feat}"].to_numpy(float)
            x1 = inv_df[f"bin2mu_{feat}"].to_numpy(float)
            rho_f = spearmanr(x0, x1).statistic if np.std(x0) > 1e-9 and np.std(x1) > 1e-9 else np.nan
            med_abs = float(np.median(np.abs(x1 - x0)))
            print(f"  {feat:10s}: rho={rho_f:+.3f}, med|diff|={med_abs:.4f} (nat_med={np.median(x0):.3f} -> bin_med={np.median(x1):.3f})")


if __name__ == "__main__":
    main()
