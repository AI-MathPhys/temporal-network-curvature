"""Live FIT IoT-LAB Grenoble M3 hardware runner for Experiments 6 & 7:

32 protocol M3 boards + 8 co-channel burst-jammer M3 boards spanning a ~60 m
Grenoble corridor (IEEE 802.15.4 channel 26, TX -17 dBm, unmodified RIOT OS
2022.07 GNRC MAC + multi-hop relay firmware + OML hardware power monitoring).

Stages executed inside a single reservation (48 min cap, ~33 min active):
  Stage 1: 15 s idle OML baseline + 32x80 directed link PRR calibration
           -> empirical P_hat and exact 95% Clopper-Pearson box [P_lo, P_hi].
  Stage 2: Offline optimization & SHA-256 pre-registration lock of 8 matched-
           budget (B=6) control strategies + heterogeneous-p_e Exact 2-hop,
           monotone Certified Bounds [L(P_lo), H(P_hi)], Sandwich Midpoint,
           and 1-shot Relay Hetero-DMP predictions (for both 2-hop and 4-hop).
  Stage 3a: Live 2-hop quiet corridor (4 randomized blocks x 8 strategies x 10 msgs).
  Stage 3b: Live 4-hop quiet corridor (8 randomized blocks x 8 strategies x 10 msgs).
  Stage 4:  Live 4-hop co-channel burst-jammer stress test (8 jammer M3 boards
            at +3 dBm; 32x40 jammed PRR probe + 6 blocks x 8 strategies x 10 msgs).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
import subprocess
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np


# =============================================================================
# 1. Exact pure-NumPy Clopper-Pearson & Heterogeneous-p_e Multi-Hop Theory
# =============================================================================
def canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _binom_cdf(k: int, n: int, p: float) -> float:
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    lp = math.log(p)
    lq = math.log(1.0 - p)
    ln_fact = math.lgamma(n + 1)
    s = 0.0
    for j in range(0, k + 1):
        s += math.exp(ln_fact - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq)
    return min(1.0, max(0.0, s))


def _binom_sf(k: int, n: int, p: float) -> float:
    """P(Bin(n, p) >= k)."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    if p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 1.0
    lp = math.log(p)
    lq = math.log(1.0 - p)
    ln_fact = math.lgamma(n + 1)
    s = 0.0
    for j in range(k, n + 1):
        s += math.exp(ln_fact - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq)
    return min(1.0, max(0.0, s))


def clopper_pearson_matrix(counts: np.ndarray, n_trials: int, alpha: float = 0.05) -> tuple[np.ndarray, np.ndarray]:
    """Exact 1 - alpha Clopper-Pearson confidence box [P_lo, P_hi] via lookup table."""
    lo_tbl = np.zeros(n_trials + 1, dtype=np.float64)
    hi_tbl = np.ones(n_trials + 1, dtype=np.float64)
    half = 0.5 * alpha
    for k in range(n_trials + 1):
        if k > 0:
            a, b = 0.0, k / float(n_trials)
            for _ in range(52):
                mid = 0.5 * (a + b)
                if _binom_sf(k, n_trials, mid) < half:
                    a = mid
                else:
                    b = mid
            lo_tbl[k] = 0.5 * (a + b)
        if k < n_trials:
            a, b = k / float(n_trials), 1.0
            for _ in range(52):
                mid = 0.5 * (a + b)
                if _binom_cdf(k, n_trials, mid) > half:
                    a = mid
                else:
                    b = mid
            hi_tbl[k] = 0.5 * (a + b)
    c_int = np.clip(np.asarray(counts, dtype=np.int64), 0, n_trials)
    P_lo = lo_tbl[c_int]
    P_hi = hi_tbl[c_int]
    np.fill_diagonal(P_lo, 0.0)
    np.fill_diagonal(P_hi, 0.0)
    return P_lo, P_hi


def relay_eff_matrix(P: np.ndarray, k_fwd: int = 1) -> np.ndarray:
    Q = 1.0 - np.power(1.0 - np.clip(P, 0.0, 1.0), k_fwd)
    np.fill_diagonal(Q, 0.0)
    return Q


def hop1_probs(src: int, count_map: dict[int, int], P: np.ndarray) -> np.ndarray:
    n = P.shape[0]
    p1 = np.zeros(n, dtype=np.float64)
    for d, c in count_map.items():
        if d != src and c > 0:
            p1[d] = 1.0 - (1.0 - float(P[src, d])) ** int(c)
    return p1


def exact_twohop_and_ub_multihop(
    src: int,
    count_map: dict[int, int],
    P: np.ndarray,
    *,
    max_hops: int = 4,
    k_fwd: int = 1,
) -> tuple[float, float, float]:
    """Return (N1_exact, N2_exact, N_UB_monotone) in unique non-source recipients.

    Proof of monotonicity of N_UB_monotone in every entry of P:
      - p1[v] = 1 - (1 - P[src, v])^{c_v} is monotone non-decreasing in P.
      - d2_mono[v] = 1 - prod_{r != src, v} (1 - p1[r] * Q[r, v]) >= P(first hit at hop 2)
        is monotone non-decreasing in P.
      - p2[v] = 1 - (1 - p1[v]) * (1 - d2_mono[v]) is exact 2-hop probability & monotone in P.
      - For h = 3..max_hops: d_h = d_{h-1} @ Q (with src zeroed) upper-bounds P(first hit at hop h)
        by Boole's union bound and is monotone non-decreasing in P.
      - ub[v] = min(1, p2[v] + sum_{h=3}^{max_hops} d_h[v]) is a rigorous, monotone upper bound!
    """
    n = P.shape[0]
    p1 = hop1_probs(src, count_map, P)
    Q = relay_eff_matrix(P, k_fwd=k_fwd)

    # Exact hop-2 activation factor from relays r != src, w
    # M[r, w] = 1 - p1[r] * Q[r, w]  (note Q[r, r] = 0 so diagonal is 1.0)
    M = 1.0 - p1[:, None] * Q
    M[src, :] = 1.0
    fail_relays = np.prod(M, axis=0)
    fail_relays[src] = 1.0

    d2_mono = 1.0 - fail_relays
    d2_mono[src] = 0.0
    p2 = 1.0 - (1.0 - p1) * fail_relays
    p2[src] = 0.0

    n1 = float(np.sum(p1))
    n2 = float(np.sum(p2))
    if max_hops <= 2:
        return n1, n2, n2

    extra = np.zeros(n, dtype=np.float64)
    d_cur = d2_mono.copy()
    for _ in range(3, max_hops + 1):
        d_next = d_cur @ Q
        d_next[src] = 0.0
        extra += d_next
        d_cur = d_next
    ub_vec = np.minimum(1.0, p2 + extra)
    ub_vec[src] = 0.0
    return n1, n2, float(np.sum(ub_vec))


def relay_hetero_dmp(
    src: int,
    count_map: dict[int, int],
    P: np.ndarray,
    *,
    max_hops: int = 4,
    k_fwd: int = 1,
) -> float:
    """1-shot relay Heterogeneous DMP (exact at hops 1-2, non-backtracking cavity at hops 3+)."""
    n = P.shape[0]
    p1 = hop1_probs(src, count_map, P)
    if max_hops <= 1:
        return float(np.sum(p1))
    Q = relay_eff_matrix(P, k_fwd=k_fwd)

    # Cavity state: P_cav[u, v] = P(u infected by round h without message from v)
    P_cav = np.repeat(p1[:, None], n, axis=1)
    P_cav[src, :] = 1.0
    np.fill_diagonal(P_cav, 0.0)

    dP_cav = np.repeat(p1[:, None], n, axis=1)
    dP_cav[src, :] = 0.0
    np.fill_diagonal(dP_cav, 0.0)

    fail_marg = 1.0 - p1
    fail_marg[src] = 0.0
    fail_cav = 1.0 - P_cav
    fail_cav[src, :] = 0.0

    for _ in range(2, max_hops + 1):
        # S[u, w] = 1 - dP_cav[u, w] * Q[u, w]
        S = 1.0 - dP_cav * Q
        S[src, :] = 1.0
        np.fill_diagonal(S, 1.0)

        # Marginal update
        prod_all = np.prod(S, axis=0)
        fail_marg = fail_marg * prod_all
        fail_marg[src] = 0.0

        # Cavity update: exclude u = v from product over u for target w
        # prod_excl[w, v] = prod_{u != v} S[u, w]
        S_T = S.T  # shape (n, n): S_T[w, u] = S[u, w]
        # Safe leave-one-out product handling zeros cleanly
        zero_cnt = np.sum(S_T <= 1e-15, axis=1)
        prod_excl = np.empty((n, n), dtype=np.float64)
        for w in range(n):
            if w == src:
                prod_excl[w, :] = 1.0
                continue
            zc = int(zero_cnt[w])
            if zc == 0:
                prod_excl[w, :] = prod_all[w] / S_T[w, :]
            elif zc == 1:
                z_idx = int(np.argmin(S_T[w, :]))
                prod_excl[w, :] = 0.0
                row_no_z = np.delete(S_T[w, :], z_idx)
                prod_excl[w, z_idx] = float(np.prod(row_no_z))
            else:
                prod_excl[w, :] = 0.0

        fail_cav = fail_cav * prod_excl
        fail_cav[src, :] = 0.0
        P_cav_new = 1.0 - fail_cav
        P_cav_new[src, :] = 1.0
        np.fill_diagonal(P_cav_new, 0.0)
        dP_cav = np.maximum(0.0, P_cav_new - P_cav)
        dP_cav[src, :] = 0.0
        P_cav = P_cav_new

    p_final = 1.0 - fail_marg
    p_final[src] = 0.0
    return float(np.sum(p_final))


def mc_relay_multihop(
    src: int,
    count_map: dict[int, int],
    P: np.ndarray,
    *,
    max_hops: int = 4,
    k_fwd: int = 1,
    n_mc: int = 4000,
    seed: int = 0,
) -> float:
    """Exact Monte Carlo verification of the 1-shot multi-hop relay protocol."""
    rng = np.random.default_rng(seed)
    n = P.shape[0]
    p1 = hop1_probs(src, count_map, P)
    Q = relay_eff_matrix(P, k_fwd=k_fwd)
    tot = 0.0
    for _ in range(n_mc):
        inf = np.zeros(n, dtype=bool)
        inf[src] = True
        u1 = rng.random(n) < p1
        u1[src] = False
        frontier = u1.copy()
        inf |= frontier
        for _h in range(2, max_hops + 1):
            relays = np.flatnonzero(frontier)
            if relays.size == 0:
                break
            nxt = np.zeros(n, dtype=bool)
            for r in relays:
                hits = rng.random(n) < Q[r]
                nxt |= hits
            nxt &= ~inf
            inf |= nxt
            frontier = nxt
        tot += float(np.sum(inf) - 1)
    return tot / float(n_mc)


# =============================================================================
# 2. Eight Matched-Budget Control Strategies (Exp 7)
# =============================================================================
STRATEGIES = [
    "persistent",
    "rate_link_strength",
    "random",
    "round_robin",
    "certified_maximin",
    "exact_2hop",
    "sandwich_midpoint",
    "hetero_dmp",
]


def _greedy_schedule(
    src: int,
    budget: int,
    elig: list[int],
    score_fn,
) -> list[int]:
    counts: dict[int, int] = defaultdict(int)
    sched: list[int] = []
    for _ in range(budget):
        best_j = elig[0]
        best_val = -1e18
        for j in elig:
            counts[j] += 1
            val = float(score_fn(counts))
            counts[j] -= 1
            if val > best_val + 1e-12:
                best_val = val
                best_j = j
        sched.append(best_j)
        counts[best_j] += 1
    return sched


def build_control_schedule(
    strategy: str,
    src: int,
    P_hat: np.ndarray,
    P_lo: np.ndarray,
    P_hi: np.ndarray,
    budget: int,
    *,
    max_hops: int = 4,
    k_fwd: int = 1,
    rng: np.random.Generator,
) -> tuple[list[int], float]:
    """Build matched-budget hop-1 schedule and return (schedule, compute_ms)."""
    t0 = time.perf_counter()
    n = P_hat.shape[0]
    row = P_hat[src]
    elig = [j for j in range(n) if j != src and row[j] > 0.02]
    if not elig:
        elig = [j for j in range(n) if j != src]

    if strategy == "persistent":
        best_j = max(elig, key=lambda j: (float(row[j]), -j))
        sched = [best_j] * budget
    elif strategy == "rate_link_strength":
        # Naive link-strength greedy concentrating on top-2 strongest PRR links (ignoring curvature)
        ranked = sorted(elig, key=lambda j: (-float(row[j]), j))
        top_k = ranked[: min(2, len(ranked))]
        sched = [top_k[i % len(top_k)] for i in range(budget)]
    elif strategy == "random":
        sched = [int(elig[int(rng.integers(0, len(elig)))]) for _ in range(budget)]
    elif strategy == "round_robin":
        sched = [elig[i % len(elig)] for i in range(budget)]
    elif strategy == "certified_maximin":
        sched = _greedy_schedule(
            src,
            budget,
            elig,
            lambda cm: exact_twohop_and_ub_multihop(src, cm, P_lo, max_hops=max_hops, k_fwd=k_fwd)[1],
        )
    elif strategy == "exact_2hop":
        sched = _greedy_schedule(
            src,
            budget,
            elig,
            lambda cm: exact_twohop_and_ub_multihop(src, cm, P_hat, max_hops=2, k_fwd=k_fwd)[1],
        )
    elif strategy == "sandwich_midpoint":
        def _mid(cm: dict[int, int]) -> float:
            _, n2, ub = exact_twohop_and_ub_multihop(src, cm, P_hat, max_hops=max_hops, k_fwd=k_fwd)
            return math.sqrt(max(1e-12, (1.0 + n2) * (1.0 + ub))) - 1.0
        sched = _greedy_schedule(src, budget, elig, _mid)
    elif strategy == "hetero_dmp":
        sched = _greedy_schedule(
            src,
            budget,
            elig,
            lambda cm: relay_hetero_dmp(src, cm, P_hat, max_hops=max_hops, k_fwd=k_fwd),
        )
    else:
        raise ValueError(f"Unknown strategy: {strategy}")

    compute_ms = (time.perf_counter() - t0) * 1000.0
    return sched, compute_ms


def evaluate_schedule_predictions(
    src: int,
    sched: list[int],
    P_hat: np.ndarray,
    P_lo: np.ndarray,
    P_hi: np.ndarray,
    *,
    max_hops: int,
    k_fwd: int = 1,
) -> dict[str, float]:
    cm: dict[int, int] = defaultdict(int)
    for d in sched:
        cm[d] += 1
    n1_hat, n2_hat, ub_hat = exact_twohop_and_ub_multihop(src, cm, P_hat, max_hops=max_hops, k_fwd=k_fwd)
    _, n2_lo, _ = exact_twohop_and_ub_multihop(src, cm, P_lo, max_hops=max_hops, k_fwd=k_fwd)
    _, _, ub_hi = exact_twohop_and_ub_multihop(src, cm, P_hi, max_hops=max_hops, k_fwd=k_fwd)
    dmp_hat = relay_hetero_dmp(src, cm, P_hat, max_hops=max_hops, k_fwd=k_fwd)
    mid_hat = math.sqrt(max(1e-12, (1.0 + n2_hat) * (1.0 + ub_hat))) - 1.0
    return {
        "pred_n1_hat": n1_hat,
        "pred_n2_hat": n2_hat,
        "pred_ub_hat": ub_hat,
        "pred_mid_hat": mid_hat,
        "pred_dmp_hat": dmp_hat,
        "cert_lo_box": n2_lo,
        "cert_hi_box": ub_hi,
        "cert_width_box": ub_hi - n2_lo,
    }


# =============================================================================
# 3. Live FIT IoT-LAB Grenoble M3 Hardware Execution
# =============================================================================
def select_corridor_nodes(free: list[dict[str, Any]], n_reserve: int = 44) -> list[dict[str, Any]]:
    """Select n_reserve M3 boards evenly spanning the ~62 m Grenoble south corridor."""
    south = [n for n in free if 0.0 <= n["y"] <= 6.5]
    north = [n for n in free if 21.5 <= n["y"] <= 29.0]
    pool = south if len(south) >= n_reserve else north
    if len(pool) < n_reserve:
        raise RuntimeError(f"Not enough free corridor M3 nodes: south={len(south)}, north={len(north)}")
    pool.sort(key=lambda d: (d["x"], d["z"], d["y"]))
    idxs = np.linspace(0, len(pool) - 1, n_reserve, dtype=int)
    chosen = [pool[int(i)] for i in idxs]
    return chosen


def run_live_exp6_7(
    out_dir: Path,
    *,
    channel: int = 26,
    duration_min: int = 48,
    n_probes: int = 80,
    budget: int = 6,
    k_fwd: int = 1,
    n_msgs: int = 10,
    blocks_2hop: int = 4,
    blocks_4hop_quiet: int = 8,
    blocks_4hop_jam: int = 6,
) -> dict[str, Any]:
    from run_live_iotlab_hardware import (
        SerialSession,
        configure_and_verify_radios,
        get_free_grenoble_m3,
        integrate_deployment_energy,
        parse_tagged_lines,
        submit_specific_nodes,
        wait_for_oml_flush,
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    free = get_free_grenoble_m3()
    reserved = select_corridor_nodes(free, n_reserve=44)
    res_ids = [n["nid"] for n in reserved]
    exp_id = submit_specific_nodes("curvature_live_exp6_7_multihop", duration_min, res_ids)

    trials_rows: list[dict[str, Any]] = []
    msg_rows: list[dict[str, Any]] = []
    proto_nodes: list[dict[str, Any]] = []
    jam_nodes: list[dict[str, Any]] = []
    idle_window = (0.0, 0.0)
    chosen_tx_dbm = -17
    P_hat = np.zeros((32, 32), dtype=np.float64)
    P_lo = np.zeros((32, 32), dtype=np.float64)
    P_hi = np.zeros((32, 32), dtype=np.float64)
    P_jam = np.zeros((32, 32), dtype=np.float64)
    cal_cnt = np.zeros((32, 32), dtype=np.int64)
    lock_sha256 = ""
    lock_payload: dict[str, Any] = {}

    try:
        sess = SerialSession(exp_id)
        time.sleep(3.5)

        pairs0 = [(n["name"], idx + 1) for idx, n in enumerate(reserved)]
        confirmed = configure_and_verify_radios(sess, pairs0, channel, -17, 0)
        healthy = [n for n in reserved if n["name"] in confirmed]
        healthy.sort(key=lambda d: (d["x"], d["z"], d["y"]))
        print(f"[Exp 6-7] Verified responsive M3 boards: {len(healthy)}/{len(reserved)}", flush=True)
        if len(healthy) < 40:
            raise RuntimeError(f"Only {len(healthy)} responsive M3 boards (need 40: 32 proto + 8 jammer)")

        # Pick 8 evenly spaced interior jammer boards and 32 protocol boards spanning the full corridor
        jam_positions = set(np.linspace(2, len(healthy) - 3, 8, dtype=int).tolist())
        jam_nodes = [healthy[i] for i in sorted(jam_positions)]
        rem_nodes = [healthy[i] for i in range(len(healthy)) if i not in jam_positions]
        proto_idxs = np.linspace(0, len(rem_nodes) - 1, 32, dtype=int)
        proto_nodes = [rem_nodes[int(i)] for i in proto_idxs]
        spare_nodes = [n for n in healthy if n not in proto_nodes and n not in jam_nodes]

        n_nodes = len(proto_nodes)
        proto_names = [n["name"] for n in proto_nodes]
        jam_names = [n["name"] for n in jam_nodes]
        name_to_idx = {nm: idx for idx, nm in enumerate(proto_names)}
        proto_pairs = [(nm, idx + 1) for idx, nm in enumerate(proto_names)]
        jam_pairs = [(nm, 51 + idx) for idx, nm in enumerate(jam_names)]
        spare_pairs = [(n["name"], 91 + idx) for idx, n in enumerate(spare_nodes)]

        # Silence relays & jammers across ALL nodes
        for n in healthy:
            sess.send(n["name"], "relaymode 0", pause_s=0.01)
            sess.send(n["name"], "bgstop", pause_s=0.01)
        time.sleep(0.3)

        # Quick TX power verification (-17 dBm target; step to -12 dBm only if corridor is disconnected)
        chosen_tx_dbm = -17
        for cand_dbm in (-17, -12):
            configure_and_verify_radios(sess, proto_pairs, channel, cand_dbm, 0)
            sess.clear_buffer()
            test_senders = [0, 10, 21, 31]
            for s_i in test_senders:
                sess.send(proto_names[s_i], "probe 915 15 12", pause_s=0.01)
                time.sleep(0.28)
            time.sleep(0.25)
            rx_rows = parse_tagged_lines(sess.snapshot_lines(), "RX")
            pc: dict[tuple[int, int], int] = defaultdict(int)
            for _, rnm, flds in rx_rows:
                if len(flds) >= 6 and int(flds[0]) == 915 and rnm in name_to_idx:
                    pc[(int(flds[3]) - 1, name_to_idx[rnm])] += 1
            degs = [sum(1 for r in range(n_nodes) if r != s and pc[(s, r)] >= 1) for s in test_senders]
            mean_deg = float(np.mean(degs))
            print(f"[Exp 6-7] Quick power check {cand_dbm:+3d} dBm: degs={degs} (mean={mean_deg:.1f}/31)", flush=True)
            if cand_dbm == -17 and 3.5 <= mean_deg <= 20.0:
                chosen_tx_dbm = -17
                break
            elif cand_dbm == -12:
                chosen_tx_dbm = -12
        print(f"[Exp 6-7] Locked protocol TX power = {chosen_tx_dbm} dBm (channel {channel})", flush=True)
        configure_and_verify_radios(sess, proto_pairs, channel, chosen_tx_dbm, 0)
        configure_and_verify_radios(sess, jam_pairs, channel, 3, 0)
        if spare_pairs:
            configure_and_verify_radios(sess, spare_pairs, channel, -17, 0)

        # =====================================================================
        # STAGE 1: 15 s idle OML baseline + 32x80 directed link PRR calibration
        # =====================================================================
        print("[Stage 1] Measuring 15 s idle hardware power baseline (32 proto boards silent)...", flush=True)
        idle_t0 = time.time()
        time.sleep(15.0)
        idle_t1 = time.time()
        idle_window = (idle_t0, idle_t1)

        print(f"[Stage 1] Directed link PRR calibration ({n_nodes}x{n_probes} broadcast probes)...", flush=True)
        sess.clear_buffer()
        for s_idx, nm in enumerate(proto_names):
            sess.send(nm, f"probe 950 {n_probes} 12", pause_s=0.01)
            time.sleep(n_probes * 0.012 + 0.14)
        time.sleep(0.5)

        rx_cal = parse_tagged_lines(sess.snapshot_lines(), "RX")
        cal_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
        for _, rnm, flds in rx_cal:
            if len(flds) >= 10 and int(flds[0]) == 950 and rnm in name_to_idx:
                try:
                    s_i = int(flds[3]) - 1
                except ValueError:
                    continue
                r_i = name_to_idx[rnm]
                if 0 <= s_i < n_nodes and s_i != r_i:
                    cal_cnt[s_i, r_i] += 1

        P_hat = np.clip(cal_cnt / float(n_probes), 0.0, 1.0)
        np.fill_diagonal(P_hat, 0.0)
        P_lo, P_hi = clopper_pearson_matrix(cal_cnt, n_probes, alpha=0.05)

        active_links = P_hat[P_hat > 0.02]
        inter_links = P_hat[(P_hat >= 0.10) & (P_hat <= 0.85)]
        mean_deg_cal = float(np.mean(np.sum(P_hat > 0.05, axis=1)))
        print(
            f"[Stage 1] Calibrated 32x32 P_hat: {active_links.size}/992 active (>0.02), "
            f"{inter_links.size} transitional [0.10,0.85], mean_deg(>0.05)={mean_deg_cal:.2f}/31",
            flush=True,
        )

        # =====================================================================
        # STAGE 2: Offline schedule optimization & SHA-256 pre-registration lock
        # =====================================================================
        # Pick 10 diverse sources spanning corridor ends (deep 3-4 hop) and interior (2-3 hop)
        cand_sources = []
        for s in range(n_nodes):
            deg = int(np.sum(P_hat[s] > 0.05))
            if deg >= 3:
                cand_sources.append((s, deg, float(proto_nodes[s]["x"])))
        if len(cand_sources) < n_msgs:
            cand_sources = [(s, int(np.sum(P_hat[s] > 0.02)), float(proto_nodes[s]["x"])) for s in range(n_nodes)]
        cand_sources.sort(key=lambda t: t[2])
        src_idxs = np.linspace(0, len(cand_sources) - 1, n_msgs, dtype=int)
        sources = [int(cand_sources[int(i)][0]) for i in src_idxs]
        print(
            f"[Stage 2] Selected {len(sources)} corridor sources (x-ordered): "
            + ", ".join(f"{s}(x={proto_nodes[s]['x']:.1f}m,deg={int(np.sum(P_hat[s]>0.05))})" for s in sources),
            flush=True,
        )

        # Freeze schedules & predictions for BOTH 2-hop (Stage 3a) and 4-hop (Stages 3b & 4)
        frozen_by_regime: dict[str, dict[str, Any]] = {}
        for regime_name, mh in (("quiet_2hop", 2), ("multihop_4hop", 4)):
            scheds_pol: dict[str, list[list[int]]] = {}
            compute_ms_pol: dict[str, float] = {}
            preds_per_msg: dict[str, list[dict[str, float]]] = {}
            preds_mean: dict[str, dict[str, float]] = {}

            for p_idx, strat in enumerate(STRATEGIES):
                rng_p = np.random.default_rng(2026900 + 100 * mh + p_idx)
                s_list: list[list[int]] = []
                c_times: list[float] = []
                p_list: list[dict[str, float]] = []
                for src in sources:
                    sc, cms = build_control_schedule(
                        strat, src, P_hat, P_lo, P_hi, budget, max_hops=mh, k_fwd=k_fwd, rng=rng_p
                    )
                    s_list.append(sc)
                    c_times.append(cms)
                    p_list.append(
                        evaluate_schedule_predictions(src, sc, P_hat, P_lo, P_hi, max_hops=mh, k_fwd=k_fwd)
                    )
                scheds_pol[strat] = s_list
                compute_ms_pol[strat] = float(np.mean(c_times))
                preds_per_msg[strat] = p_list
                preds_mean[strat] = {
                    k: float(np.mean([d[k] for d in p_list])) for k in p_list[0].keys()
                }

            # Pairwise robust certificates across the 8 strategies (both mean & per-source)
            pair_certs = []
            for i_a, sa in enumerate(STRATEGIES):
                for i_b, sb in enumerate(STRATEGIES):
                    if i_a == i_b:
                        continue
                    lo_b = preds_mean[sb]["cert_lo_box"]
                    hi_a = preds_mean[sa]["cert_hi_box"]
                    if lo_b > hi_a:
                        pair_certs.append({
                            "winner": sb,
                            "loser": sa,
                            "winner_cert_lo_box": lo_b,
                            "loser_cert_hi_box": hi_a,
                            "margin": lo_b - hi_a,
                        })

            frozen_by_regime[regime_name] = {
                "max_hops": mh,
                "schedules": scheds_pol,
                "mean_compute_ms": compute_ms_pol,
                "preds_per_msg": preds_per_msg,
                "preds_mean": preds_mean,
                "robust_pairwise_certificates": pair_certs,
            }
            print(
                f"[Stage 2] Frozen {regime_name} (max_hops={mh}, {len(pair_certs)} robust pair certs): "
                + ", ".join(
                    f"{s[:6]}={preds_mean[s]['pred_dmp_hat']:.2f}[{preds_mean[s]['cert_lo_box']:.2f},{preds_mean[s]['cert_hi_box']:.2f}]"
                    for s in STRATEGIES
                ),
                flush=True,
            )

        lock_payload = {
            "experiment": "live_fit_iotlab_grenoble_m3_exp6_7_multihop_certified",
            "iotlab_exp_id": exp_id,
            "site": "grenoble",
            "rf_channel": channel,
            "tx_power_dbm": chosen_tx_dbm,
            "n_nodes_protocol": n_nodes,
            "n_nodes_jammer": len(jam_nodes),
            "proto_nodes": proto_nodes,
            "jam_nodes": jam_nodes,
            "n_probes_per_node": n_probes,
            "budget_hop1": budget,
            "relay_nfwd": k_fwd,
            "sources": sources,
            "strategies": STRATEGIES,
            "regimes": frozen_by_regime,
        }
        lock_sha256 = canonical_sha256(lock_payload)
        (out_dir / "hw_exp6_7_frozen_lock.json").write_text(
            json.dumps({"payload_sha256": lock_sha256, "payload": lock_payload}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(f"[Stage 2] Pre-registered SHA-256 lock written: {lock_sha256[:16]}...", flush=True)

        # Helper to execute one randomized-block phase on live M3 hardware
        pol_codes = {s: 20 + i for i, s in enumerate(STRATEGIES)}
        run_counter = 400

        def run_hardware_phase(
            phase_name: str,
            regime_key: str,
            max_hops: int,
            n_blocks: int,
            slot_s: float,
            relay_slot_ms: int,
            relay_guard_ms: int,
            relay_hop_guard_ms: int,
            jammer_active: bool,
            rng_seed: int,
        ) -> None:
            nonlocal run_counter
            reg = frozen_by_regime[regime_key]
            scheds_pol = reg["schedules"]
            preds_per_msg = reg["preds_per_msg"]
            preds_mean = reg["preds_mean"]
            comp_ms_pol = reg["mean_compute_ms"]

            for nm in proto_names:
                sess.send(
                    nm,
                    f"relaymode 1 {k_fwd} 6 {relay_slot_ms} {relay_guard_ms} {max_hops} {relay_hop_guard_ms}",
                    pause_s=0.012,
                )
            time.sleep(0.45)

            rng_ord = random.Random(rng_seed)
            for blk in range(n_blocks):
                order = list(STRATEGIES)
                rng_ord.shuffle(order)
                for strat in order:
                    run_counter += 1
                    pcode = pol_codes[strat]
                    sess.clear_buffer()
                    t_start = time.time()

                    for m_idx, (src, dst_list) in enumerate(zip(sources, scheds_pol[strat])):
                        msg_t0 = time.time()
                        dst_args = " ".join(str(d + 1) for d in dst_list)
                        sess.send(proto_names[src], f"txlist {run_counter} {m_idx} {pcode} 10 {dst_args}", pause_s=0.0)
                        rem = slot_s - (time.time() - msg_t0)
                        if rem > 0.0:
                            time.sleep(rem)

                    time.sleep(0.35)
                    t_end = time.time()

                    lines = sess.snapshot_lines()
                    rx_rows = parse_tagged_lines(lines, "RX")
                    txl_rows = parse_tagged_lines(lines, "TXLIST_DONE")

                    hop_sets: list[dict[int, set[int]]] = [defaultdict(set) for _ in range(max_hops + 1)]
                    total_by_msg: dict[int, set[int]] = defaultdict(set)
                    hop2_le_by_msg: dict[int, set[int]] = defaultdict(set)
                    hop3_plus_only_by_msg: dict[int, set[int]] = defaultdict(set)
                    max_hop_obs = 0
                    n_rx_frames = 0

                    for _, rnm, flds in rx_rows:
                        if len(flds) >= 10 and rnm in name_to_idx:
                            try:
                                if int(flds[0]) != run_counter:
                                    continue
                                m_i = int(flds[2])
                                hop = int(flds[7])
                            except ValueError:
                                continue
                            r_i = name_to_idx[rnm]
                            if 0 <= m_i < n_msgs and r_i != sources[m_i]:
                                n_rx_frames += 1
                                total_by_msg[m_i].add(r_i)
                                if 1 <= hop <= max_hops:
                                    hop_sets[hop][m_i].add(r_i)
                                if hop <= 2:
                                    hop2_le_by_msg[m_i].add(r_i)
                                if hop > max_hop_obs:
                                    max_hop_obs = hop

                    for m_i in range(n_msgs):
                        hop3_plus_only_by_msg[m_i] = total_by_msg[m_i] - hop2_le_by_msg[m_i]

                    sent_tot = 0
                    for _, _, f in txl_rows:
                        if len(f) >= 8:
                            try:
                                if int(f[0]) == run_counter:
                                    sent_tot += int(f[4])
                            except ValueError:
                                continue

                    tot_per_msg = [len(total_by_msg[m_i]) for m_i in range(n_msgs)]
                    h1_per_msg = [len(hop_sets[1][m_i]) for m_i in range(n_msgs)]
                    h2_le_per_msg = [len(hop2_le_by_msg[m_i]) for m_i in range(n_msgs)]
                    h3p_only_per_msg = [len(hop3_plus_only_by_msg[m_i]) for m_i in range(n_msgs)]

                    for m_i in range(n_msgs):
                        pm = preds_per_msg[strat][m_i]
                        msg_rows.append({
                            "phase": phase_name,
                            "max_hops": max_hops,
                            "jammer_active": int(jammer_active),
                            "block_idx": blk,
                            "strategy": strat,
                            "msg_idx": m_i,
                            "source_idx": sources[m_i],
                            "source_x_m": float(proto_nodes[sources[m_i]]["x"]),
                            "obs_hop1_unique": h1_per_msg[m_i],
                            "obs_hop2_le_unique": h2_le_per_msg[m_i],
                            "obs_hop3plus_only_unique": h3p_only_per_msg[m_i],
                            "obs_total_unique": tot_per_msg[m_i],
                            **pm,
                        })

                    pm_avg = preds_mean[strat]
                    trials_rows.append({
                        "execution_mode": "live_fit_iotlab_grenoble_m3_exp6_7",
                        "iotlab_exp_id": exp_id,
                        "phase": phase_name,
                        "max_hops": max_hops,
                        "jammer_active": int(jammer_active),
                        "block_idx": blk,
                        "strategy": strat,
                        "tx_power_dbm": chosen_tx_dbm,
                        "offered_hop1_tx": n_msgs * budget,
                        "sent_hop1_confirmed": sent_tot,
                        "mean_hop1_unique": float(np.mean(h1_per_msg)),
                        "mean_hop2_le_unique": float(np.mean(h2_le_per_msg)),
                        "mean_hop3plus_only_unique": float(np.mean(h3p_only_per_msg)),
                        "mean_total_unique": float(np.mean(tot_per_msg)),
                        "total_unique_deliveries": int(sum(tot_per_msg)),
                        "max_hop_observed": max_hop_obs,
                        "n_rx_frames": n_rx_frames,
                        "compute_ms": comp_ms_pol[strat],
                        **pm_avg,
                        "t_start_unix": t_start,
                        "t_end_unix": t_end,
                    })

                recent = trials_rows[-len(STRATEGIES):]
                by_s = {r["strategy"]: r for r in recent}
                print(
                    f"[{phase_name} Blk {blk+1}/{n_blocks}] "
                    + ", ".join(
                        f"{s[:5]}={by_s[s]['mean_total_unique']:.2f}(h3+{by_s[s]['mean_hop3plus_only_unique']:.2f})"
                        for s in STRATEGIES
                    ),
                    flush=True,
                )

            for nm in proto_names:
                sess.send(nm, "relaymode 0", pause_s=0.01)
            time.sleep(0.25)

        # =====================================================================
        # STAGE 3a: Live 2-hop quiet corridor (4 blocks x 8 strategies x 10 msgs)
        # =====================================================================
        print("[Stage 3a] Starting live 2-hop quiet corridor (max_hops=2)...", flush=True)
        run_hardware_phase(
            phase_name="quiet_2hop",
            regime_key="quiet_2hop",
            max_hops=2,
            n_blocks=blocks_2hop,
            slot_s=0.45,
            relay_slot_ms=8,
            relay_guard_ms=75,
            relay_hop_guard_ms=220,
            jammer_active=False,
            rng_seed=2026911,
        )

        # =====================================================================
        # STAGE 3b: Live 4-hop quiet corridor (8 blocks x 8 strategies x 10 msgs)
        # =====================================================================
        print("[Stage 3b] Starting live 4-hop quiet corridor (max_hops=4)...", flush=True)
        run_hardware_phase(
            phase_name="quiet_4hop",
            regime_key="multihop_4hop",
            max_hops=4,
            n_blocks=blocks_4hop_quiet,
            slot_s=1.25,
            relay_slot_ms=7,
            relay_guard_ms=75,
            relay_hop_guard_ms=230,
            jammer_active=False,
            rng_seed=2026912,
        )

        # =====================================================================
        # STAGE 4: Live 4-hop co-channel burst-jammer stress test (8 jammers ON)
        # =====================================================================
        print(f"[Stage 4] Activating {len(jam_names)} co-channel burst-jammer M3 nodes (+3 dBm, bgstart 5 1 10)...", flush=True)
        for nm in jam_names:
            sess.send(nm, "bgstart 5 1 10", pause_s=0.015)
        time.sleep(0.4)

        # Measure empirical jammed PRR matrix (40 probes/node) for diagnostic comparison
        n_jam_probes = 40
        print(f"[Stage 4] Measuring jammed PRR matrix ({n_nodes}x{n_jam_probes} probes under burst interference)...", flush=True)
        sess.clear_buffer()
        for nm in proto_names:
            sess.send(nm, f"probe 951 {n_jam_probes} 12", pause_s=0.01)
            time.sleep(n_jam_probes * 0.012 + 0.12)
        time.sleep(0.4)
        rx_jcal = parse_tagged_lines(sess.snapshot_lines(), "RX")
        jcal_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
        for _, rnm, flds in rx_jcal:
            if len(flds) >= 10 and int(flds[0]) == 951 and rnm in name_to_idx:
                try:
                    s_i = int(flds[3]) - 1
                except ValueError:
                    continue
                r_i = name_to_idx[rnm]
                if 0 <= s_i < n_nodes and s_i != r_i:
                    jcal_cnt[s_i, r_i] += 1
        P_jam = np.clip(jcal_cnt / float(n_jam_probes), 0.0, 1.0)
        np.fill_diagonal(P_jam, 0.0)
        print(
            f"[Stage 4] Jammed P_jam mean_active={P_jam[P_hat > 0.05].mean() if np.any(P_hat > 0.05) else 0:.3f} "
            f"(vs quiet {P_hat[P_hat > 0.05].mean() if np.any(P_hat > 0.05) else 0:.3f})",
            flush=True,
        )

        print("[Stage 4] Starting live 4-hop co-channel burst-jammer blocks (max_hops=4)...", flush=True)
        run_hardware_phase(
            phase_name="jammer_4hop",
            regime_key="multihop_4hop",
            max_hops=4,
            n_blocks=blocks_4hop_jam,
            slot_s=1.25,
            relay_slot_ms=7,
            relay_guard_ms=75,
            relay_hop_guard_ms=230,
            jammer_active=True,
            rng_seed=2026913,
        )

        for nm in jam_names:
            sess.send(nm, "bgstop", pause_s=0.015)
        sess.close()
    finally:
        print(f"[Exp 6-7] Stopping FIT IoT-LAB experiment {exp_id}...", flush=True)
        subprocess.run(["iotlab-experiment", "stop", "-i", str(exp_id)], check=False)

    # Integrate real OML voltage/current power consumption traces
    proto_names = [n["name"] for n in proto_nodes]
    cons_dir = Path.home() / ".iot-lab" / str(exp_id) / "consumption"
    wait_for_oml_flush(cons_dir, len(proto_nodes))

    idle_e = integrate_deployment_energy(cons_dir, proto_names, idle_window[0], idle_window[1])
    idle_power_w = idle_e["mean_total_power_w"]
    n_oml_idle = int(idle_e["n_nodes_monitored"])
    print(
        f"[OML] Measured {n_oml_idle}-node idle = {idle_power_w:.4f} W "
        f"({idle_power_w / max(1, n_oml_idle) * 1000.0:.2f} mW/node)",
        flush=True,
    )

    for row in trials_rows:
        e_info = integrate_deployment_energy(cons_dir, proto_names, row["t_start_unix"], row["t_end_unix"])
        e_tot = float(e_info["energy_total_j"])
        row["energy_total_j"] = e_tot
        row["mean_power_w"] = float(e_info["mean_total_power_w"])
        row["deliveries_per_joule"] = row["total_unique_deliveries"] / max(e_tot, 1e-6)
        row["oml_nodes_monitored"] = int(e_info["n_nodes_monitored"])

    # Write output CSVs and metadata JSON
    trials_csv = out_dir / "hw_exp6_7_trials.csv"
    with trials_csv.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(trials_rows[0].keys()))
        w.writeheader()
        w.writerows(trials_rows)

    msgs_csv = out_dir / "hw_exp6_7_messages.csv"
    with msgs_csv.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(msg_rows[0].keys()))
        w.writeheader()
        w.writerows(msg_rows)

    meta = {
        "iotlab_exp_id": exp_id,
        "site": "grenoble",
        "rf_channel": channel,
        "tx_power_dbm": chosen_tx_dbm,
        "n_nodes_protocol": len(proto_nodes),
        "n_nodes_jammer": len(jam_nodes),
        "proto_nodes": proto_nodes,
        "jam_nodes": jam_nodes,
        "n_probes_per_node": n_probes,
        "cal_counts": cal_cnt.tolist(),
        "P_hat": P_hat.tolist(),
        "P_lo": P_lo.tolist(),
        "P_hi": P_hi.tolist(),
        "P_jam": P_jam.tolist(),
        "oml_nodes_monitored_idle": n_oml_idle,
        "idle_power_w_total": idle_power_w,
        "idle_power_mw_per_node": idle_power_w / max(1, n_oml_idle) * 1000.0,
        "prediction_lock_sha256": lock_sha256,
        "n_trial_rows": len(trials_rows),
        "n_message_rows": len(msg_rows),
    }
    (out_dir / "hw_exp6_7_meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"[Exp 6-7] COMPLETE! {len(trials_rows)} trials, {len(msg_rows)} msg evaluations -> {out_dir}", flush=True)
    return meta


def run_selftest() -> None:
    """Fast local mathematical verification of Clopper-Pearson, bounds, and 1-shot relay DMP vs MC."""
    rng = np.random.default_rng(42)
    n = 32
    xs = np.linspace(0.0, 62.0, n)
    dist = np.abs(xs[:, None] - xs[None, :])
    P_true = np.where(dist < 14.0, np.clip(0.92 * np.exp(-dist / 10.0), 0.0, 0.95), 0.0)
    np.fill_diagonal(P_true, 0.0)
    cnt = rng.binomial(80, P_true)
    P_hat = cnt / 80.0
    P_lo, P_hi = clopper_pearson_matrix(cnt, 80, alpha=0.05)
    assert np.all(P_lo <= P_hat + 1e-12) and np.all(P_hat <= P_hi + 1e-12)
    cov = float(np.mean((P_true >= P_lo) & (P_true <= P_hi)))
    print(f"[Selftest] 95% Clopper-Pearson empirical coverage on 32x32 matrix: {cov:.4f}")

    # Verify exact 2-hop, 4-hop sandwich bounds, and 1-shot relay DMP against MC
    for src in (0, 15):
        sched, cms = build_control_schedule("hetero_dmp", src, P_hat, P_lo, P_hi, 6, max_hops=4, k_fwd=1, rng=rng)
        cm: dict[int, int] = defaultdict(int)
        for d in sched:
            cm[d] += 1
        n1, n2, ub4 = exact_twohop_and_ub_multihop(src, cm, P_true, max_hops=4, k_fwd=1)
        dmp2 = relay_hetero_dmp(src, cm, P_true, max_hops=2, k_fwd=1)
        dmp4 = relay_hetero_dmp(src, cm, P_true, max_hops=4, k_fwd=1)
        mc2 = mc_relay_multihop(src, cm, P_true, max_hops=2, k_fwd=1, n_mc=5000, seed=10 + src)
        mc4 = mc_relay_multihop(src, cm, P_true, max_hops=4, k_fwd=1, n_mc=5000, seed=20 + src)
        assert abs(dmp2 - n2) < 1e-12, f"2-hop DMP mismatch: {dmp2} vs {n2}"
        assert n2 - 0.15 <= mc4 <= ub4 + 0.15, f"Sandwich violation: {n2} <= {mc4} <= {ub4}"
        print(
            f"[Selftest] src={src:2d} (opt {cms:.2f}ms): "
            f"2-hop exact={n2:.3f} vs MC={mc2:.3f} | "
            f"4-hop sandwich=[{n2:.3f}, {ub4:.3f}], DMP={dmp4:.3f}, MC={mc4:.3f}"
        )
    print("[Selftest] ALL CHECKS PASSED!")


def main() -> None:
    parser = argparse.ArgumentParser(description="Live FIT IoT-LAB Grenoble M3 Exps 6 & 7 multi-hop certified runner")
    parser.add_argument("--selftest", action="store_true", help="Run local mathematical self-test (no hardware)")
    parser.add_argument("--out-dir", type=Path, default=Path.home() / "curvature_live_exp6_7")
    parser.add_argument("--duration-min", type=int, default=48)
    args = parser.parse_args()
    if args.selftest:
        run_selftest()
        return
    run_live_exp6_7(args.out_dir, duration_min=args.duration_min)


if __name__ == "__main__":
    main()
