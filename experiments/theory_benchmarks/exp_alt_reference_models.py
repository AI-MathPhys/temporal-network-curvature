#!/usr/bin/env python3
"""Experiment 1: Robustness to Alternative Reference Models & Controlled Interaction Redistribution.

Evaluates the curvature principle, rank-tail spectrum L_X(m; D), Corollary 2 worst-case
response discrepancy sup_m |Delta L(m)|, two-hop branching-saturation balance, Temporal DMP,
and full single-hit / same-partner r=2 / distinct-partner r=2 cascades across FIVE conditions:

  1. native                  : Empirical temporal network
  2. global_shuffle          : Global timestamp permutation (preserves edge multiset & timestamps)
  3. node_lifetime           : Node-lifetime-preserving timestamp permutation P[L_V]
  4. edge_lifetime           : Edge-lifetime-preserving timestamp permutation P[L_E]
  5. activity_redistribution : Activity-preserving partner redistribution (simultaneous or
                               narrow-bin degree-preserving rewiring preserving direction /
                               bipartite roles and individual activity schedules)

Every reference model logs explicit constraint-preservation verification diagnostics and
flags low-freedom networks (<10% events randomized). Supports --pilot (36 stratified streams)
and full cohort (up to 165 Atlas streams x 10 realizations x 3 horizons x 3 p values).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import sys
import time as pytime
from pathlib import Path

import numpy as np
import pandas as pd
from numba import njit
from scipy import stats

from temporal_curvature.paths import get_paths
from temporal_curvature.shards import build_shard_index, compute_mu, load_shard
from temporal_curvature.multiplicity import (
    classify_dominance,
    discrete_second_difference,
    extract_source_dyad_counts,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_response,
)
from temporal_curvature.twohop import (
    cascade_distinct_partner_rhit,
    cascade_same_partner_rhit,
    contagion_simple,
    exact_twohop_operator,
    finite_n_closure,
    temporal_dmp_si,
)


# ---------------------------------------------------------------------------
# Stream-level conventional timing descriptors (burstiness B, IET CV, sync CV)
# ---------------------------------------------------------------------------
@njit(cache=True)
def stream_timing_stats(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, n: int):
    """Return (burstiness_B, iet_cv, synchrony_cv) for a CSR temporal stream."""
    if len(time) < 4:
        return np.nan, np.nan, np.nan
    last_t = np.full(n, -1.0, np.float64)
    sum_dt = 0.0
    sum_dt2 = 0.0
    cnt_dt = 0
    for e in range(len(time)):
        te = time[e]
        for k in range(ptr[e], ptr[e + 1]):
            u = flat[k]
            lt = last_t[u]
            if lt >= 0.0:
                dt = te - lt
                if dt > 0.0:
                    sum_dt += dt
                    sum_dt2 += dt * dt
                    cnt_dt += 1
            last_t[u] = te
    if cnt_dt < 2:
        b_val = np.nan
        cv_val = np.nan
    else:
        mean_dt = sum_dt / cnt_dt
        var_dt = max(0.0, sum_dt2 / cnt_dt - mean_dt * mean_dt)
        sd_dt = math.sqrt(var_dt)
        cv_val = sd_dt / max(mean_dt, 1e-12)
        b_val = (sd_dt - mean_dt) / max(sd_dt + mean_dt, 1e-12)

    # Synchrony CV across 100 uniform time bins
    t_span = time[-1] - time[0]
    if t_span <= 0.0:
        sync_cv = 0.0
    else:
        nb = 100
        bins = np.zeros(nb, np.float64)
        inv_bw = nb / t_span
        t0 = time[0]
        for e in range(len(time)):
            bi = int((time[e] - t0) * inv_bw)
            if bi >= nb:
                bi = nb - 1
            elif bi < 0:
                bi = 0
            bins[bi] += 1.0
        mb = bins.mean()
        sb = math.sqrt(max(0.0, (bins * bins).mean() - mb * mb))
        sync_cv = sb / max(mb, 1e-12)
    return b_val, cv_val, sync_cv


# ---------------------------------------------------------------------------
# Bipartiteness check for undirected dyadic graphs
# ---------------------------------------------------------------------------
def detect_bipartite_dyadic(flat: np.ndarray, n: int) -> tuple[bool, np.ndarray]:
    """Return (is_bipartite, side_array in {0, 1}) for undirected dyadic flat array."""
    u = flat[0::2]
    v = flat[1::2]
    adj: list[list[int]] = [[] for _ in range(n)]
    for a, b in zip(u, v):
        ia, ib = int(a), int(b)
        adj[ia].append(ib)
        adj[ib].append(ia)
    color = np.full(n, -1, dtype=np.int8)
    for start in range(n):
        if color[start] != -1 or not adj[start]:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            cur = stack.pop()
            nc = 1 - color[cur]
            for nxt in adj[cur]:
                if color[nxt] == -1:
                    color[nxt] = nc
                    stack.append(nxt)
                elif color[nxt] != nc:
                    return False, np.zeros(n, dtype=np.int8)
    color[color < 0] = 0
    return True, color


# ---------------------------------------------------------------------------
# Reference Model 1: Global Timestamp Permutation
# ---------------------------------------------------------------------------
def make_global_shuffle(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, seed: int):
    rng = np.random.default_rng(seed)
    n_ev = len(time)
    perm = rng.permutation(n_ev)
    t_assigned = time[perm]
    frac_moved = float(np.mean(t_assigned != time))
    order = np.argsort(t_assigned, kind="stable")
    t_out = t_assigned[order]
    sizes = np.diff(ptr)[order]
    ptr_out = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_out = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order]).astype(np.int64)
    return t_out, ptr_out, flat_out, frac_moved


# ---------------------------------------------------------------------------
# Reference Model 2: Node-Lifetime-Preserving Timestamp Permutation P[L_V]
# ---------------------------------------------------------------------------
@njit(cache=True)
def _node_lifetime_mcmc(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, n: int, seed: int):
    """Exact detailed-balance MCMC timestamp swaps preserving global timestamps & exact node [a_v, b_v]."""
    np.random.seed(seed)
    n_ev = len(time)
    node_min = np.full(n, 1e300, np.float64)
    node_max = np.full(n, -1e300, np.float64)
    for e in range(n_ev):
        te = time[e]
        for k in range(ptr[e], ptr[e + 1]):
            u = flat[k]
            if te < node_min[u]:
                node_min[u] = te
            if te > node_max[u]:
                node_max[u] = te

    # Event admissible bounds [L_e, R_e] and boundary multiplicity counts
    l_ev = np.empty(n_ev, np.float64)
    r_ev = np.empty(n_ev, np.float64)
    cnt_min = np.zeros(n, np.int32)
    cnt_max = np.zeros(n, np.int32)
    for e in range(n_ev):
        te = time[e]
        le = -1e300
        re = 1e300
        for k in range(ptr[e], ptr[e + 1]):
            u = flat[k]
            if node_min[u] > le:
                le = node_min[u]
            if node_max[u] < re:
                re = node_max[u]
            if te == node_min[u]:
                cnt_min[u] += 1
            if te == node_max[u]:
                cnt_max[u] += 1
        l_ev[e] = le
        r_ev[e] = re

    t_cur = time.copy()
    # Multi-scale symmetric distance proposals for fast mixing on both short & long lifetimes
    n_steps = min(max(12 * n_ev, 30000), 600000)
    scales = np.array([8, 32, 128, 512, 2048, 8192, n_ev], dtype=np.int64)
    n_sc = len(scales)

    for _ in range(n_steps):
        e1 = np.random.randint(0, n_ev)
        sc = scales[np.random.randint(0, n_sc)]
        if sc >= n_ev:
            e2 = np.random.randint(0, n_ev)
        else:
            step = np.random.randint(1, sc + 1)
            if np.random.randint(0, 2) == 0:
                e2 = e1 + step
                if e2 >= n_ev:
                    e2 -= n_ev
            else:
                e2 = e1 - step
                if e2 < 0:
                    e2 += n_ev
        if e1 == e2:
            continue
        t1 = t_cur[e1]
        t2 = t_cur[e2]
        if t1 == t2:
            continue
        if t2 < l_ev[e1] or t2 > r_ev[e1] or t1 < l_ev[e2] or t1 > r_ev[e2]:
            continue

        # Check exact preservation of node_min / node_max counts
        a1, b1 = ptr[e1], ptr[e1 + 1]
        a2, b2 = ptr[e2], ptr[e2 + 1]
        ok = True
        for k1 in range(a1, b1):
            u = flat[k1]
            # Check if u is also in e2 (if so, u's timestamps at t1 and t2 are unchanged!)
            in_e2 = False
            for k2 in range(a2, b2):
                if flat[k2] == u:
                    in_e2 = True
                    break
            if not in_e2:
                if t1 == node_min[u] and cnt_min[u] <= 1:
                    ok = False
                    break
                if t1 == node_max[u] and cnt_max[u] <= 1:
                    ok = False
                    break
        if not ok:
            continue
        for k2 in range(a2, b2):
            v = flat[k2]
            in_e1 = False
            for k1 in range(a1, b1):
                if flat[k1] == v:
                    in_e1 = True
                    break
            if not in_e1:
                if t2 == node_min[v] and cnt_min[v] <= 1:
                    ok = False
                    break
                if t2 == node_max[v] and cnt_max[v] <= 1:
                    ok = False
                    break
        if not ok:
            continue

        # Accept swap and update boundary counts
        for k1 in range(a1, b1):
            u = flat[k1]
            if t1 == node_min[u]:
                cnt_min[u] -= 1
            if t1 == node_max[u]:
                cnt_max[u] -= 1
            if t2 == node_min[u]:
                cnt_min[u] += 1
            if t2 == node_max[u]:
                cnt_max[u] += 1
        for k2 in range(a2, b2):
            v = flat[k2]
            if t2 == node_min[v]:
                cnt_min[v] -= 1
            if t2 == node_max[v]:
                cnt_max[v] -= 1
            if t1 == node_min[v]:
                cnt_min[v] += 1
            if t1 == node_max[v]:
                cnt_max[v] += 1
        t_cur[e1] = t2
        t_cur[e2] = t1

    moved = 0
    for e in range(n_ev):
        if t_cur[e] != time[e]:
            moved += 1
    return t_cur, moved / max(n_ev, 1)


def make_node_lifetime_shuffle(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, n: int, seed: int):
    t_assigned, frac_moved = _node_lifetime_mcmc(time, ptr, flat, n, seed)
    order = np.argsort(t_assigned, kind="stable")
    t_out = t_assigned[order]
    sizes = np.diff(ptr)[order]
    ptr_out = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_out = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order]).astype(np.int64)
    return t_out, ptr_out, flat_out, float(frac_moved)


# ---------------------------------------------------------------------------
# Reference Model 3: Edge-Lifetime-Preserving Timestamp Permutation P[L_E]
# ---------------------------------------------------------------------------
def _compute_group_ids(ptr: np.ndarray, flat: np.ndarray, n: int, encoding: str) -> np.ndarray:
    n_ev = len(ptr) - 1
    if encoding == "dyadic":
        u = flat[0::2]
        v = flat[1::2]
        keys = u * np.int64(n) + v
        _, gids = np.unique(keys, return_inverse=True)
        return gids.astype(np.int64)
    mapping: dict[bytes, int] = {}
    gids = np.empty(n_ev, dtype=np.int64)
    nxt = 0
    for e in range(n_ev):
        k = flat[ptr[e] : ptr[e + 1]].tobytes()
        gid = mapping.get(k)
        if gid is None:
            gid = nxt
            mapping[k] = gid
            nxt += 1
        gids[e] = gid
    return gids


@njit(cache=True)
def _edge_lifetime_mcmc(time: np.ndarray, gids: np.ndarray, n_groups: int, seed: int):
    """Pin earliest and latest event of each edge/group; MCMC swap timestamps among all interior events."""
    np.random.seed(seed)
    n_ev = len(time)
    first_idx = np.full(n_groups, -1, np.int64)
    last_idx = np.full(n_groups, -1, np.int64)
    for e in range(n_ev):
        g = gids[e]
        if first_idx[g] == -1:
            first_idx[g] = e
        last_idx[g] = e

    # Identify movable interior events
    n_int = 0
    for e in range(n_ev):
        g = gids[e]
        if e != first_idx[g] and e != last_idx[g]:
            n_int += 1

    t_cur = time.copy()
    if n_int < 2:
        return t_cur, 0.0, n_int / max(n_ev, 1)

    int_idx = np.empty(n_int, np.int64)
    l_int = np.empty(n_int, np.float64)
    r_int = np.empty(n_int, np.float64)
    pos = 0
    for e in range(n_ev):
        g = gids[e]
        if e != first_idx[g] and e != last_idx[g]:
            int_idx[pos] = e
            l_int[pos] = time[first_idx[g]]
            r_int[pos] = time[last_idx[g]]
            pos += 1

    n_steps = min(max(12 * n_int, 30000), 600000)
    scales = np.array([8, 32, 128, 512, 2048, 8192, n_int], dtype=np.int64)
    n_sc = len(scales)

    for _ in range(n_steps):
        i1 = np.random.randint(0, n_int)
        sc = scales[np.random.randint(0, n_sc)]
        if sc >= n_int:
            i2 = np.random.randint(0, n_int)
        else:
            step = np.random.randint(1, sc + 1)
            if np.random.randint(0, 2) == 0:
                i2 = i1 + step
                if i2 >= n_int:
                    i2 -= n_int
            else:
                i2 = i1 - step
                if i2 < 0:
                    i2 += n_int
        if i1 == i2:
            continue
        e1 = int_idx[i1]
        e2 = int_idx[i2]
        t1 = t_cur[e1]
        t2 = t_cur[e2]
        if t1 == t2:
            continue
        if l_int[i1] <= t2 <= r_int[i1] and l_int[i2] <= t1 <= r_int[i2]:
            t_cur[e1] = t2
            t_cur[e2] = t1

    moved = 0
    for e in range(n_ev):
        if t_cur[e] != time[e]:
            moved += 1
    return t_cur, moved / max(n_ev, 1), n_int / max(n_ev, 1)


def make_edge_lifetime_shuffle(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, gids: np.ndarray, n_groups: int, seed: int):
    t_assigned, frac_moved, frac_interior = _edge_lifetime_mcmc(time, gids, n_groups, seed)
    order = np.argsort(t_assigned, kind="stable")
    t_out = t_assigned[order]
    sizes = np.diff(ptr)[order]
    ptr_out = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_out = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order]).astype(np.int64)
    return t_out, ptr_out, flat_out, float(frac_moved), float(frac_interior)


# ---------------------------------------------------------------------------
# Reference Model 4: Activity-Preserving Partner Redistribution
# ---------------------------------------------------------------------------
@njit(cache=True)
def _dyadic_bin_swaps(
    bin_starts: np.ndarray,
    bin_ends: np.ndarray,
    u_in: np.ndarray,
    v_in: np.ndarray,
    is_directed: bool,
    is_bipartite: bool,
    bip_side: np.ndarray,
    seed: int,
):
    """Degree-preserving 2-edge swaps inside each temporal bin; preserves per-bin node activity schedules."""
    np.random.seed(seed)
    u = u_in.copy()
    v = v_in.copy()
    n_bins = len(bin_starts)
    for b in range(n_bins):
        lo = bin_starts[b]
        hi = bin_ends[b]
        m = hi - lo
        if m < 2:
            continue
        n_swaps = 6 * m
        for _ in range(n_swaps):
            i = lo + np.random.randint(0, m)
            j = lo + np.random.randint(0, m)
            if i == j:
                continue
            ui, vi = u[i], v[i]
            uj, vj = u[j], v[j]
            if is_directed:
                # Preserve exact out-degree (u) and in-degree (v) per bin
                if ui != vj and uj != vi:
                    v[i] = vj
                    v[j] = vi
            else:
                if np.random.randint(0, 2) == 0:
                    # (ui, vj) and (uj, vi)
                    if ui != vj and uj != vi:
                        if (not is_bipartite) or (bip_side[ui] != bip_side[vj] and bip_side[uj] != bip_side[vi]):
                            v[i] = vj
                            v[j] = vi
                else:
                    # (ui, uj) and (vi, vj)
                    if ui != uj and vi != vj:
                        if (not is_bipartite) or (bip_side[ui] != bip_side[uj] and bip_side[vi] != bip_side[vj]):
                            v[i] = uj
                            u[j] = vi

    # Compute fraction of events whose unordered partner pair actually changed
    changed = 0
    n_ev = len(u)
    for e in range(n_ev):
        a0 = u_in[e] if u_in[e] < v_in[e] else v_in[e]
        b0 = v_in[e] if u_in[e] < v_in[e] else u_in[e]
        a1 = u[e] if u[e] < v[e] else v[e]
        b1 = v[e] if u[e] < v[e] else u[e]
        if a0 != a1 or b0 != b1:
            changed += 1
    return u, v, changed / max(n_ev, 1)


@njit(cache=True)
def _group_bin_swaps(bin_starts: np.ndarray, bin_ends: np.ndarray, ptr: np.ndarray, flat_in: np.ndarray, seed: int):
    """Group-size & per-bin node-activity preserving member swaps between events in the same bin."""
    np.random.seed(seed)
    flat = flat_in.copy()
    n_bins = len(bin_starts)
    for b in range(n_bins):
        lo = bin_starts[b]
        hi = bin_ends[b]
        m = hi - lo
        if m < 2:
            continue
        n_swaps = 8 * m
        for _ in range(n_swaps):
            e1 = lo + np.random.randint(0, m)
            e2 = lo + np.random.randint(0, m)
            if e1 == e2:
                continue
            a1, b1 = ptr[e1], ptr[e1 + 1]
            a2, b2 = ptr[e2], ptr[e2 + 1]
            k1 = a1 + np.random.randint(0, b1 - a1)
            k2 = a2 + np.random.randint(0, b2 - a2)
            u = flat[k1]
            v = flat[k2]
            if u == v:
                continue
            # Ensure u not in e2 and v not in e1
            dup = False
            for k in range(a2, b2):
                if flat[k] == u:
                    dup = True
                    break
            if dup:
                continue
            for k in range(a1, b1):
                if flat[k] == v:
                    dup = True
                    break
            if dup:
                continue
            flat[k1] = v
            flat[k2] = u

    # Sort each group in place and count changed events
    n_ev = len(ptr) - 1
    changed = 0
    for e in range(n_ev):
        a, b = ptr[e], ptr[e + 1]
        # insertion sort small group
        for i in range(a + 1, b):
            val = flat[i]
            j = i - 1
            while j >= a and flat[j] > val:
                flat[j + 1] = flat[j]
                j -= 1
            flat[j + 1] = val
        diff = False
        for i in range(a, b):
            if flat[i] != flat_in[i]:
                diff = True
                break
        if diff:
            changed += 1
    return flat, changed / max(n_ev, 1)


def select_redistribution_bins(time: np.ndarray, mu: float, bin_ladder: list[float], min_swappable_frac: float):
    """Select smallest bin width delta = mult * mu giving >= min_swappable_frac events in multi-event bins."""
    n_ev = len(time)
    best = None
    for mult in bin_ladder:
        if mult <= 0.0:
            # Exact simultaneous timestamps
            diffs = np.r_[True, np.diff(time) > 0.0]
            starts = np.flatnonzero(diffs)
            ends = np.r_[starts[1:], n_ev]
        else:
            delta = mult * mu
            b_ids = np.floor((time - time[0]) / max(delta, 1e-12)).astype(np.int64)
            diffs = np.r_[True, b_ids[1:] != b_ids[:-1]]
            starts = np.flatnonzero(diffs)
            ends = np.r_[starts[1:], n_ev]
        sizes = ends - starts
        swappable_frac = float(sizes[sizes >= 2].sum()) / max(n_ev, 1)
        best = (mult, starts.astype(np.int64), ends.astype(np.int64), swappable_frac)
        if swappable_frac >= min_swappable_frac:
            break
    return best


def make_activity_redistribution(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    encoding: str,
    is_directed: bool,
    raw_u: np.ndarray | None,
    raw_v: np.ndarray | None,
    is_bipartite: bool,
    bip_side: np.ndarray,
    bin_starts: np.ndarray,
    bin_ends: np.ndarray,
    seed: int,
):
    if encoding == "dyadic":
        u_in = raw_u if (is_directed and raw_u is not None) else flat[0::2]
        v_in = raw_v if (is_directed and raw_v is not None) else flat[1::2]
        u_out, v_out, frac_changed = _dyadic_bin_swaps(
            bin_starts, bin_ends, u_in, v_in, is_directed, is_bipartite, bip_side, seed
        )
        n_ev = len(time)
        flat_out = np.empty(2 * n_ev, dtype=np.int64)
        flat_out[0::2] = np.minimum(u_out, v_out)
        flat_out[1::2] = np.maximum(u_out, v_out)
        return time, ptr, flat_out, float(frac_changed)
    else:
        flat_out, frac_changed = _group_bin_swaps(bin_starts, bin_ends, ptr, flat, seed)
        return time, ptr, flat_out, float(frac_changed)


# ---------------------------------------------------------------------------
# Explicit Constraint Preservation Audit (verified on realization 0 of each model)
# ---------------------------------------------------------------------------
def verify_reference_constraints(
    t0: np.ndarray,
    ptr0: np.ndarray,
    flat0: np.ndarray,
    t1: np.ndarray,
    ptr1: np.ndarray,
    flat1: np.ndarray,
    n: int,
    encoding: str,
) -> dict[str, float | bool]:
    # 1. Exact global timestamp multiset
    ts_err = float(np.max(np.abs(np.sort(t0) - np.sort(t1)))) if len(t0) == len(t1) else float("inf")
    # 2. Exact node activity counts
    deg0 = np.bincount(flat0, minlength=n)
    deg1 = np.bincount(flat1, minlength=n)
    node_act_exact = bool(np.array_equal(deg0, deg1))
    # 3. Node lifetimes [a_v, b_v]
    def _node_bounds(tt, pp, ff):
        t_inc = np.repeat(tt, np.diff(pp))
        lo = np.full(n, np.inf)
        hi = np.full(n, -np.inf)
        np.minimum.at(lo, ff, t_inc)
        np.maximum.at(hi, ff, t_inc)
        return lo, hi

    lo0, hi0 = _node_bounds(t0, ptr0, flat0)
    lo1, hi1 = _node_bounds(t1, ptr1, flat1)
    span = max(float(t0[-1] - t0[0]), 1e-12)
    active = deg0 > 0
    node_lt_err = float(
        max(np.max(np.abs(lo0[active] - lo1[active])), np.max(np.abs(hi0[active] - hi1[active]))) / span
    )

    # 4. Edge/group multiset & edge lifetimes
    if encoding == "dyadic":
        k0 = flat0[0::2] * np.int64(n) + flat0[1::2]
        k1 = flat1[0::2] * np.int64(n) + flat1[1::2]
        u0, c0 = np.unique(k0, return_counts=True)
        u1, c1 = np.unique(k1, return_counts=True)
        edge_multiset_exact = bool(np.array_equal(u0, u1) and np.array_equal(c0, c1))
        if edge_multiset_exact:
            _, inv0 = np.unique(k0, return_inverse=True)
            _, inv1 = np.unique(k1, return_inverse=True)
            ng = len(u0)
            elo0, ehi0 = np.full(ng, np.inf), np.full(ng, -np.inf)
            elo1, ehi1 = np.full(ng, np.inf), np.full(ng, -np.inf)
            np.minimum.at(elo0, inv0, t0)
            np.maximum.at(ehi0, inv0, t0)
            np.minimum.at(elo1, inv1, t1)
            np.maximum.at(ehi1, inv1, t1)
            edge_lt_err = float(max(np.max(np.abs(elo0 - elo1)), np.max(np.abs(ehi0 - ehi1))) / span)
        else:
            edge_lt_err = float("nan")
    else:
        d0: dict[bytes, list[float]] = {}
        for e in range(len(t0)):
            d0.setdefault(flat0[ptr0[e] : ptr0[e + 1]].tobytes(), []).append(float(t0[e]))
        d1: dict[bytes, list[float]] = {}
        for e in range(len(t1)):
            d1.setdefault(flat1[ptr1[e] : ptr1[e + 1]].tobytes(), []).append(float(t1[e]))
        edge_multiset_exact = (set(d0.keys()) == set(d1.keys())) and all(len(d0[k]) == len(d1[k]) for k in d0)
        if edge_multiset_exact:
            edge_lt_err = float(
                max(max(abs(min(d0[k]) - min(d1[k])), abs(max(d0[k]) - max(d1[k]))) for k in d0) / span
            )
        else:
            edge_lt_err = float("nan")

    return {
        "preserves_global_timestamps": bool(ts_err <= 1e-9),
        "preserves_node_activity_counts": node_act_exact,
        "preserves_edge_multiset": edge_multiset_exact,
        "node_lifetime_rel_err": node_lt_err,
        "edge_lifetime_rel_err": edge_lt_err,
    }


# ---------------------------------------------------------------------------
# Evaluate one stream on fixed paired (t0, src, seeds3) sets
# ---------------------------------------------------------------------------
def evaluate_stream_on_pairs(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    n: int,
    deadline: float,
    pairs: list[tuple[float, int, np.ndarray, int]],
    p_list: list[float],
    psi_tables: dict[tuple[int, float], np.ndarray],
    m_max: int = 256,
):
    """Evaluate pooled rank spectrum, 2-hop, DMP, and full MC (r=1, same r=2, distinct r=2) on fixed pairs."""
    c_chunks = []
    n_pairs = len(pairs)
    n_active_pairs = 0
    total_contacts = 0.0
    total_partners = 0.0

    # Accumulators per p
    acc = {
        p: {
            "m1_raw": 0.0,
            "g1_sat": 0.0,
            "g2_tree": 0.0,
            "g2_net": 0.0,
            "n2_exact": 0.0,
            "n_master": 0.0,
            "n_dmp": 0.0,
            "mc_r1": 0.0,
            "mc_same_r2": 0.0,
            "mc_dist_r2": 0.0,
        }
        for p in p_list
    }

    # Group pairs by window t0 so each segment is sliced ONCE per window!
    win_groups: dict[float, list[tuple[int, np.ndarray, int]]] = {}
    for t0, src, seeds3, rseed in pairs:
        win_groups.setdefault(t0, []).append((src, seeds3, rseed))

    for t0, src_list in win_groups.items():
        lo = int(np.searchsorted(time, t0))
        hi = int(np.searchsorted(time, t0 + deadline, side="right"))
        if hi <= lo:
            for _ in src_list:
                for p in p_list:
                    acc[p]["n2_exact"] += 1.0
                    acc[p]["n_master"] += 1.0
                    acc[p]["n_dmp"] += 1.0
                    acc[p]["mc_r1"] += 1.0
            continue

        seg_t = time[lo:hi] - t0
        seg_ptr = ptr[lo : hi + 1] - ptr[lo]
        seg_flat = flat[ptr[lo] : ptr[hi]]

        for src, seeds3, rseed in src_list:
            cnts = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, src)
            if len(cnts) > 0:
                n_active_pairs += 1
                total_contacts += float(cnts.sum())
                total_partners += float(len(cnts))
                c_chunks.append(cnts)

            for p in p_list:
                m1_r, g1_s, g2_tr, g2_ne, _ = exact_twohop_operator(seg_t, seg_ptr, seg_flat, n, deadline, src, p)
                n_dmp = temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, deadline, src, p)
                n_mc1 = float(contagion_simple(seg_t, seg_ptr, seg_flat, n, p, deadline, src, rseed + int(p * 1000)))
                n_s2 = float(
                    cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, 2, deadline, seeds3, rseed + 77 + int(p * 1000))
                    - len(seeds3)
                )
                n_d2 = float(
                    cascade_distinct_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, 2, deadline, seeds3, rseed + 131 + int(p * 1000))
                    - len(seeds3)
                )
                acc[p]["m1_raw"] += m1_r
                acc[p]["g1_sat"] += g1_s
                acc[p]["g2_tree"] += g2_tr
                acc[p]["g2_net"] += g2_ne
                acc[p]["n2_exact"] += 1.0 + g1_s + g2_ne
                acc[p]["n_master"] += finite_n_closure(g1_s, g2_ne, n, r2_cap=4.0)
                acc[p]["n_dmp"] += n_dmp
                acc[p]["mc_r1"] += n_mc1
                acc[p]["mc_same_r2"] += n_s2
                acc[p]["mc_dist_r2"] += n_d2

    if c_chunks:
        c_all = np.concatenate(c_chunks)
        cmax = int(c_all.max())
        L = rank_tail_spectrum(c_all, m_max=max(m_max, cmax))
    else:
        c_all = np.zeros(0, dtype=np.int64)
        L = np.zeros(m_max, dtype=np.float64)

    mean_M = total_contacts / max(n_pairs, 1)
    mean_D = total_partners / max(n_pairs, 1)
    mean_mult = total_contacts / max(total_partners, 1.0) if total_partners > 0 else 1.0

    # Local efficiencies e_Psi = sum Psi(c) / sum c via exact Abel sum & direct evaluation
    local_eff = {}
    for p in p_list:
        for r in (1, 2):
            psi = psi_tables[(r, p)]
            if len(c_all) > 0:
                if int(c_all.max()) < len(psi):
                    e_dir = local_efficiency_per_contact(c_all, psi)
                else:
                    psi_big = threshold_response(r, p, int(c_all.max()) + 2)
                    e_dir = local_efficiency_per_contact(c_all, psi_big)
            else:
                e_dir = 0.0
            local_eff[(r, p)] = e_dir
        # Normalize per-pair means
        for k in acc[p]:
            acc[p][k] /= max(n_pairs, 1)

    return {
        "L": L,
        "mean_M": mean_M,
        "mean_D": mean_D,
        "mean_mult": mean_mult,
        "active_pair_frac": n_active_pairs / max(n_pairs, 1),
        "local_eff": local_eff,
        "acc": acc,
    }


# ---------------------------------------------------------------------------
# Worker: run all 5 reference conditions on one network across all horizons
# ---------------------------------------------------------------------------
def process_one_network(task: dict) -> list[dict]:
    did = task["dataset_id"]
    shard_path = Path(task["shard_path"])
    family = task["family"]
    domain = task["curated_domain"]
    n_real = task["n_realizations"]
    horizons = task["horizons"]
    p_list = task["p_list"]
    bin_ladder = task["bin_ladder"]
    min_swap_frac = task["min_swappable_frac"]
    base_seed = task["seed"]

    st = load_shard(shard_path)
    if st is None:
        return []
    time, ptr, flat, n, encoding = st["time"], st["ptr"], st["flat"], st["n"], st["encoding"]
    meta = st["meta"]
    if len(time) < 500 or n < 20:
        return []
    mu = compute_mu(time, ptr, flat)
    if not np.isfinite(mu) or mu <= 0:
        return []

    # Load raw directed src/dst if dyadic & directed (for role-preserving partner redistribution)
    is_directed = bool(meta.get("directed", False)) and (encoding == "dyadic")
    raw_u = None
    raw_v = None
    is_bipartite = False
    bip_side = np.zeros(n, dtype=np.int8)
    if encoding == "dyadic":
        if is_directed:
            z = np.load(shard_path, allow_pickle=False)
            t_raw = z["time"].astype(np.float64)
            s_raw = z["src"].astype(np.int64)
            d_raw = z["dst"].astype(np.int64)
            keep = (s_raw != d_raw) & (s_raw >= 0) & (d_raw >= 0)
            t_raw, s_raw, d_raw = t_raw[keep], s_raw[keep], d_raw[keep]
            order = np.argsort(t_raw, kind="stable")
            s_raw, d_raw = s_raw[order][: len(time)], d_raw[order][: len(time)]
            # Remap to same 0..n-1 node indices as load_shard
            raw_flat = np.empty(2 * len(time), dtype=np.int64)
            raw_flat[0::2] = np.minimum(s_raw, d_raw)
            raw_flat[1::2] = np.maximum(s_raw, d_raw)
            uniq, _ = np.unique(raw_flat, return_inverse=True)
            raw_u = np.searchsorted(uniq, s_raw).astype(np.int64)
            raw_v = np.searchsorted(uniq, d_raw).astype(np.int64)
        else:
            is_bipartite, bip_side = detect_bipartite_dyadic(flat, n)

    # Precompute group IDs (for edge_lifetime) and redistribution bin partition
    gids = _compute_group_ids(ptr, flat, n, encoding)
    n_groups = int(gids.max()) + 1 if len(gids) else 0
    bin_mult, bin_starts, bin_ends, swappable_frac = select_redistribution_bins(
        time, mu, bin_ladder, min_swap_frac
    )

    # Precompute Psi tables up to c_max=4096
    psi_tables = {(r, p): threshold_response(r, p, 4096) for r in (1, 2) for p in p_list}

    # Build paired (t0, src, seeds3) sets per eligible horizon from NATIVE
    span = float(time[-1] - time[0])
    horizon_pairs: dict[float, list[tuple[float, int, np.ndarray, int]]] = {}
    rng_w = np.random.default_rng(base_seed)
    for d_mult in horizons:
        deadline = d_mult * mu
        if span < 2.0 * deadline:
            continue
        max_start = time[-1] - 2.0 * deadline
        cand = np.flatnonzero(time <= max_start)
        if len(cand) < 12:
            continue
        chosen_idx = cand[np.linspace(0, len(cand) - 1, 12, dtype=np.int64)]
        pairs = []
        for wi, i0 in enumerate(chosen_idx):
            t0 = float(time[i0])
            lo = int(np.searchsorted(time, t0))
            hi = int(np.searchsorted(time, t0 + deadline, side="right"))
            if hi - lo < 10:
                continue
            seg_t = time[lo:hi] - t0
            seg_ptr = ptr[lo : hi + 1] - ptr[lo]
            seg_flat = flat[ptr[lo] : ptr[hi]]
            first_k = min(max(1, int(np.searchsorted(seg_t, mu))), len(seg_ptr) - 1)
            active = np.unique(seg_flat[: seg_ptr[first_k]])
            if len(active) < 4:
                continue
            for si in range(3):
                s_seed = int(base_seed + 10000 * int(d_mult) + 100 * wi + si)
                srng = np.random.default_rng(s_seed)
                chosen_nodes = srng.choice(active, size=min(4, len(active)), replace=False).astype(np.int64)
                pairs.append((t0, int(chosen_nodes[0]), chosen_nodes[:3].copy(), s_seed))
        if len(pairs) >= 12:
            horizon_pairs[d_mult] = pairs

    if not horizon_pairs:
        return []

    # Native timing stats and native horizon evaluations
    b_nat, cv_nat, sync_nat = stream_timing_stats(time, ptr, flat, n)
    native_eval = {
        d_mult: evaluate_stream_on_pairs(time, ptr, flat, n, d_mult * mu, pairs, p_list, psi_tables)
        for d_mult, pairs in horizon_pairs.items()
    }

    # Pre-generate the R realizations for each of the 4 reference models (reused across all horizons!)
    ref_names = ["global_shuffle", "node_lifetime", "edge_lifetime", "activity_redistribution"]
    rows_out: list[dict] = []

    for ref_name in ref_names:
        frac_rand_list = []
        frac_int_list = []
        b_ref_list, cv_ref_list, sync_ref_list = [], [], []
        audit0 = None

        # Accumulate per-horizon across realizations
        ref_evals: dict[float, list[dict]] = {d_mult: [] for d_mult in horizon_pairs}

        for r_idx in range(n_real):
            rseed = int(base_seed + 500003 * (ref_names.index(ref_name) + 1) + 997 * r_idx)
            if ref_name == "global_shuffle":
                tr, pr, fr, fmov = make_global_shuffle(time, ptr, flat, rseed)
                fint = 1.0
            elif ref_name == "node_lifetime":
                tr, pr, fr, fmov = make_node_lifetime_shuffle(time, ptr, flat, n, rseed)
                fint = 1.0
            elif ref_name == "edge_lifetime":
                tr, pr, fr, fmov, fint = make_edge_lifetime_shuffle(time, ptr, flat, gids, n_groups, rseed)
            else:
                tr, pr, fr, fmov = make_activity_redistribution(
                    time,
                    ptr,
                    flat,
                    encoding,
                    is_directed,
                    raw_u,
                    raw_v,
                    is_bipartite,
                    bip_side,
                    bin_starts,
                    bin_ends,
                    rseed,
                )
                fint = swappable_frac

            frac_rand_list.append(fmov)
            frac_int_list.append(fint)
            if r_idx == 0:
                audit0 = verify_reference_constraints(time, ptr, flat, tr, pr, fr, n, encoding)

            br, cvr, syncr = stream_timing_stats(tr, pr, fr, n)
            b_ref_list.append(br)
            cv_ref_list.append(cvr)
            sync_ref_list.append(syncr)

            for d_mult, pairs in horizon_pairs.items():
                ref_evals[d_mult].append(
                    evaluate_stream_on_pairs(tr, pr, fr, n, d_mult * mu, pairs, p_list, psi_tables)
                )

        mean_frac_rand = float(np.mean(frac_rand_list))
        mean_frac_int = float(np.mean(frac_int_list))
        low_freedom = bool(mean_frac_rand < 0.10)
        b_ref_m = float(np.nanmean(b_ref_list))
        cv_ref_m = float(np.nanmean(cv_ref_list))
        sync_ref_m = float(np.nanmean(sync_ref_list))

        for d_mult, ev_list in ref_evals.items():
            nat = native_eval[d_mult]
            # Pad spectra to common max length and compute contact-weighted (exact ensemble) L_ref(m)
            # Pooling counts across realizations handles any empty realization (M_ref == 0) cleanly!
            mlen = max([len(nat["L"])] + [len(ev["L"]) for ev in ev_list])
            L_nat = np.zeros(mlen, dtype=np.float64)
            L_nat[: len(nat["L"])] = nat["L"]
            L_ref_mat = np.zeros((len(ev_list), mlen), dtype=np.float64)
            w_ref = np.zeros(len(ev_list), dtype=np.float64)
            for ri, ev in enumerate(ev_list):
                L_ref_mat[ri, : len(ev["L"])] = ev["L"]
                w_ref[ri] = float(ev["mean_M"])
            w_sum = float(w_ref.sum())
            if w_sum > 0.0:
                L_ref_mean = (L_ref_mat * w_ref[:, None]).sum(axis=0) / w_sum
            else:
                L_ref_mean = L_ref_mat.mean(axis=0)
            dL = L_nat - L_ref_mean

            dom_class = classify_dominance(L_nat, L_ref_mean)
            # Fraction of realizations where native dominates ref
            dom_nat_frac = float(np.mean([classify_dominance(L_nat, L_ref_mat[ri]) == "orig_dominates_all_m" for ri in range(len(ev_list))]))
            dom_ref_frac = float(np.mean([classify_dominance(L_nat, L_ref_mat[ri]) == "shuf_dominates_all_m" for ri in range(len(ev_list))]))
            dom_any_frac = dom_nat_frac + dom_ref_frac

            # Corollary 2 worst-case concave response discrepancy: sup_m |L_nat(m) - L_ref(m)|
            sup_abs_dL = float(np.max(np.abs(dL)))
            k_star = int(np.argmax(np.abs(dL))) + 1
            signed_max_dL = float(dL[k_star - 1])
            max_pos_dL = float(np.max(dL))
            min_neg_dL = float(np.min(dL))

            # Scalar quantities
            M_nat = nat["mean_M"]
            M_ref = float(np.mean([ev["mean_M"] for ev in ev_list]))
            D_nat = nat["mean_D"]
            D_ref = float(np.mean([ev["mean_D"] for ev in ev_list]))
            mult_nat = nat["mean_mult"]
            mult_ref = float(np.mean([ev["mean_mult"] for ev in ev_list]))
            active_ret = float(np.mean([ev["active_pair_frac"] for ev in ev_list]))
            dln_M = math.log(max(M_ref, 1e-9) / max(M_nat, 1e-9))
            dln_mult = math.log(max(mult_nat, 1e-9) / max(mult_ref, 1e-9))
            d_L1 = float(L_nat[0] - L_ref_mean[0])

            for p in p_list:
                # Local exact efficiencies e_Psi = E[sum Psi] / E[M] (contact-weighted across realizations!)
                e1_nat = nat["local_eff"][(1, p)]
                e2_nat = nat["local_eff"][(2, p)]
                if w_sum > 0.0:
                    e1_ref = float(sum(ev["local_eff"][(1, p)] * ev["mean_M"] for ev in ev_list) / w_sum)
                    e2_ref = float(sum(ev["local_eff"][(2, p)] * ev["mean_M"] for ev in ev_list) / w_sum)
                else:
                    e1_ref = 0.0
                    e2_ref = 0.0

                # Exact Abel check against Corollary 2 bound for normalized concave kernel Psi_1(c)/p in C_1
                # Note: Psi_1(c)/p satisfies Psi(0)=0, Psi(1)=1, nonnegative, concave!
                psi1_norm = threshold_response(1, p, mlen + 1) / p
                d2_psi1_norm = discrete_second_difference(psi1_norm)
                abel_de1_norm = float(np.dot(dL, d2_psi1_norm))
                dir_de1_norm = (e1_nat - e1_ref) / p
                cor2_ratio = abs(dir_de1_norm) / max(sup_abs_dL, 1e-12)

                # Two-hop, DMP, and MC cascade means (averaged over realizations)
                def _rmean(key):
                    return float(np.mean([ev["acc"][p][key] for ev in ev_list]))

                g1_nat, g1_ref = nat["acc"][p]["g1_sat"], _rmean("g1_sat")
                m1_nat, m1_ref = nat["acc"][p]["m1_raw"], _rmean("m1_raw")
                g2t_nat, g2t_ref = nat["acc"][p]["g2_tree"], _rmean("g2_tree")
                g2n_nat, g2n_ref = nat["acc"][p]["g2_net"], _rmean("g2_net")
                n2_nat, n2_ref = nat["acc"][p]["n2_exact"], _rmean("n2_exact")
                nm_nat, nm_ref = nat["acc"][p]["n_master"], _rmean("n_master")
                dmp_nat, dmp_ref = nat["acc"][p]["n_dmp"], _rmean("n_dmp")
                mc1_nat, mc1_ref = nat["acc"][p]["mc_r1"], _rmean("mc_r1")
                s2_nat, s2_ref = nat["acc"][p]["mc_same_r2"], _rmean("mc_same_r2")
                d2_nat, d2_ref = nat["acc"][p]["mc_dist_r2"], _rmean("mc_dist_r2")

                # Branching-saturation balance S_cone - B_tree
                k_cone_nat = (g1_nat + g2n_nat) / max(m1_nat + g2t_nat, 1e-9)
                k_cone_ref = (g1_ref + g2n_ref) / max(m1_ref + g2t_ref, 1e-9)
                s_cone = math.log(max(k_cone_ref, 1e-9) / max(k_cone_nat, 1e-9))
                b_tree = math.log(max(m1_nat + g2t_nat, 1e-9) / max(m1_ref + g2t_ref, 1e-9))
                s_minus_b = s_cone - b_tree

                # Log-reach ratios (ref / native -> positive means native suppresses spreading relative to ref!)
                obs_dln_r1 = math.log(max(mc1_ref, 1e-9) / max(mc1_nat, 1e-9))
                pred_dln_n2 = math.log(max(n2_ref, 1e-9) / max(n2_nat, 1e-9))
                pred_dln_master = math.log(max(nm_ref, 1e-9) / max(nm_nat, 1e-9))
                pred_dln_dmp = math.log(max(dmp_ref, 1e-9) / max(dmp_nat, 1e-9))

                # Normalized cascade efficiency (new infections per contact)
                eff_mc1_nat = max(mc1_nat - 1.0, 0.0) / max(M_nat, 1e-9)
                eff_mc1_ref = max(mc1_ref - 1.0, 0.0) / max(M_ref, 1e-9)
                obs_dln_eff_r1 = math.log((eff_mc1_ref + 1e-4) / (eff_mc1_nat + 1e-4))
                pred_dln_local_e1 = math.log((e1_ref + 1e-6) / (e1_nat + 1e-6))

                # Multi-hit log-shift (native / ref -> positive means native amplifies reinforcement!)
                obs_dln_same_r2 = math.log((s2_nat + 0.1) / (s2_ref + 0.1))
                obs_dln_dist_r2 = math.log((d2_nat + 0.1) / (d2_ref + 0.1))
                pred_dln_local_e2 = math.log((e2_nat + 1e-6) / (e2_ref + 1e-6))

                rows_out.append(
                    {
                        "dataset_id": did,
                        "family": family,
                        "domain": domain,
                        "encoding": encoding,
                        "is_directed": is_directed,
                        "is_bipartite": is_bipartite,
                        "nodes": n,
                        "events": len(time),
                        "mu": mu,
                        "ref_model": ref_name,
                        "d_over_mu": d_mult,
                        "p": p,
                        "n_pairs": len(horizon_pairs[d_mult]),
                        "active_pair_retention": active_ret,
                        "frac_events_randomized": mean_frac_rand,
                        "frac_events_eligible_movable": mean_frac_int,
                        "low_freedom_flag": low_freedom,
                        "redistribution_bin_over_mu": bin_mult if ref_name == "activity_redistribution" else np.nan,
                        "preserves_global_timestamps": audit0["preserves_global_timestamps"],
                        "preserves_node_activity_counts": audit0["preserves_node_activity_counts"],
                        "preserves_edge_multiset": audit0["preserves_edge_multiset"],
                        "node_lifetime_rel_err": audit0["node_lifetime_rel_err"],
                        "edge_lifetime_rel_err": audit0["edge_lifetime_rel_err"],
                        "B_native": b_nat,
                        "B_ref": b_ref_m,
                        "delta_B": b_nat - b_ref_m,
                        "iet_cv_native": cv_nat,
                        "iet_cv_ref": cv_ref_m,
                        "sync_cv_native": sync_nat,
                        "sync_cv_ref": sync_ref_m,
                        "M_native": M_nat,
                        "M_ref": M_ref,
                        "D_partners_native": D_nat,
                        "D_partners_ref": D_ref,
                        "mean_mult_native": mult_nat,
                        "mean_mult_ref": mult_ref,
                        "dln_M": dln_M,
                        "dln_mult": dln_mult,
                        "delta_L1": d_L1,
                        "dominance_class": dom_class,
                        "dom_native_real_frac": dom_nat_frac,
                        "dom_ref_real_frac": dom_ref_frac,
                        "dom_any_real_frac": dom_any_frac,
                        "sup_abs_dL": sup_abs_dL,
                        "k_star_worst": k_star,
                        "signed_max_dL": signed_max_dL,
                        "max_pos_dL": max_pos_dL,
                        "min_neg_dL": min_neg_dL,
                        "e1_native": e1_nat,
                        "e1_ref": e1_ref,
                        "e2_native": e2_nat,
                        "e2_ref": e2_ref,
                        "de1_norm_direct": dir_de1_norm,
                        "de1_norm_abel": abel_de1_norm,
                        "abel_abs_err": abs(dir_de1_norm - abel_de1_norm),
                        "cor2_bound_ratio": cor2_ratio,
                        "S_cone": s_cone,
                        "B_tree": b_tree,
                        "S_minus_B": s_minus_b,
                        "n2_native": n2_nat,
                        "n2_ref": n2_ref,
                        "n_master_native": nm_nat,
                        "n_master_ref": nm_ref,
                        "n_dmp_native": dmp_nat,
                        "n_dmp_ref": dmp_ref,
                        "mc_r1_native": mc1_nat,
                        "mc_r1_ref": mc1_ref,
                        "mc_same_r2_native": s2_nat,
                        "mc_same_r2_ref": s2_ref,
                        "mc_dist_r2_native": d2_nat,
                        "mc_dist_r2_ref": d2_ref,
                        "obs_dln_r1": obs_dln_r1,
                        "pred_dln_n2": pred_dln_n2,
                        "pred_dln_master": pred_dln_master,
                        "pred_dln_dmp": pred_dln_dmp,
                        "obs_dln_eff_r1": obs_dln_eff_r1,
                        "pred_dln_local_e1": pred_dln_local_e1,
                        "obs_dln_same_r2": obs_dln_same_r2,
                        "obs_dln_dist_r2": obs_dln_dist_r2,
                        "pred_dln_local_e2": pred_dln_local_e2,
                    }
                )
    return rows_out


# ---------------------------------------------------------------------------
# Benchmarking & Metrics Aggregation (Stream-level & Deduplicated Family-level)
# ---------------------------------------------------------------------------
def eval_metrics(y_true: np.ndarray, y_pred: np.ndarray, eps_sign: float = 0.01) -> dict[str, float]:
    mask = np.isfinite(y_true) & np.isfinite(y_pred)
    yt = y_true[mask]
    yp = y_pred[mask]
    n = len(yt)
    if n < 4 or np.std(yt) < 1e-12 or np.std(yp) < 1e-12:
        return {
            "n": n,
            "pearson_r": np.nan,
            "spearman_rho": np.nan,
            "mae": float(np.mean(np.abs(yt - yp))) if n else np.nan,
            "rmse": float(np.sqrt(np.mean((yt - yp) ** 2))) if n else np.nan,
            "cal_slope": np.nan,
            "cal_intercept": np.nan,
            "sign_acc": np.nan,
        }
    r = float(stats.pearsonr(yt, yp)[0])
    rho = float(stats.spearmanr(yt, yp)[0])
    mae = float(np.mean(np.abs(yt - yp)))
    rmse = float(np.sqrt(np.mean((yt - yp) ** 2)))
    slope, intercept = np.polyfit(yp, yt, 1)
    nz = np.abs(yt) >= eps_sign
    sign_acc = float(np.mean(np.sign(yt[nz]) == np.sign(yp[nz]))) if nz.sum() >= 3 else float(np.mean(np.sign(yt) == np.sign(yp)))
    return {
        "n": int(n),
        "pearson_r": r,
        "spearman_rho": rho,
        "mae": mae,
        "rmse": rmse,
        "cal_slope": float(slope),
        "cal_intercept": float(intercept),
        "sign_acc": sign_acc,
    }


def cv_linear_predictor(X: np.ndarray, y: np.ndarray, groups: np.ndarray) -> np.ndarray:
    """5-fold group-blocked ridge/OLS OOS prediction for multi-feature timing baseline."""
    uniq_g = np.unique(groups)
    n = len(y)
    preds = np.full(n, np.nan, dtype=np.float64)
    if len(uniq_g) < 5:
        return preds
    rng = np.random.default_rng(20261211)
    perm_g = rng.permutation(uniq_g)
    folds = np.array_split(perm_g, 5)
    for fg in folds:
        te = np.isin(groups, fg)
        tr = ~te
        Xtr, ytr = X[tr], y[tr]
        Xte = X[te]
        valid = np.all(np.isfinite(Xtr), axis=1) & np.isfinite(ytr)
        if valid.sum() < X.shape[1] + 2:
            continue
        Xtr_v, ytr_v = Xtr[valid], ytr[valid]
        mu_x = Xtr_v.mean(axis=0)
        sd_x = np.where(Xtr_v.std(axis=0) > 1e-9, Xtr_v.std(axis=0), 1.0)
        Ztr = np.column_stack([np.ones(len(Xtr_v)), (Xtr_v - mu_x) / sd_x])
        Zte = np.column_stack([np.ones(len(Xte)), np.nan_to_num((Xte - mu_x) / sd_x)])
        reg = np.eye(Ztr.shape[1]) * 1e-2
        reg[0, 0] = 0.0
        beta = np.linalg.solve(Ztr.T @ Ztr + reg, Ztr.T @ ytr_v)
        preds[te] = Zte @ beta
    return preds


def build_benchmark_tables(df: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Compute stream-level and deduplicated family-level predictor benchmarks across ref models x horizons x p."""
    rows_bench = []
    rows_dom = []

    for level in ("stream", "family"):
        if level == "stream":
            sub_base = df.copy()
        else:
            num_cols = [c for c in df.columns if pd.api.types.is_numeric_dtype(df[c])]
            sub_base = (
                df.groupby(["family", "ref_model", "d_over_mu", "p"], as_index=False)
                .agg(
                    {
                        **{c: "mean" for c in num_cols if c not in ("d_over_mu", "p")},
                        "domain": "first",
                        "dominance_class": lambda s: s.mode().iloc[0] if len(s.mode()) else "crossing_spectra",
                        "low_freedom_flag": "mean",
                    }
                )
            )
            sub_base["low_freedom_flag"] = sub_base["low_freedom_flag"] >= 0.5

        for (ref_model, d_mult, p), grp in sub_base.groupby(["ref_model", "d_over_mu", "p"]):
            # Evaluate on BOTH all eligible cases AND high-freedom cases (>=10% events randomized)
            for subset_tag, g in [("all_eligible", grp), ("high_freedom_only", grp[~grp["low_freedom_flag"]])]:
                if len(g) < 6:
                    continue
                if level == "stream" and p == 0.20 and subset_tag == "all_eligible":
                    rows_dom.append(
                        {
                            "ref_model": ref_model,
                            "d_over_mu": d_mult,
                            "n_streams": len(g),
                            "n_families": g["family"].nunique(),
                            "frac_low_freedom": float(g["low_freedom_flag"].mean()),
                            "mean_frac_randomized": float(g["frac_events_randomized"].mean()),
                            "median_frac_randomized": float(g["frac_events_randomized"].median()),
                            "frac_native_dominates": float((g["dominance_class"] == "orig_dominates_all_m").mean()),
                            "frac_ref_dominates": float((g["dominance_class"] == "shuf_dominates_all_m").mean()),
                            "frac_crossing": float((g["dominance_class"] == "crossing_spectra").mean()),
                            "frac_identical": float((g["dominance_class"] == "identical").mean()),
                            "mean_real_dominance_rate": float(g["dom_any_real_frac"].mean()),
                            "median_sup_abs_dL": float(g["sup_abs_dL"].median()),
                            "p90_sup_abs_dL": float(g["sup_abs_dL"].quantile(0.90)),
                            "max_abel_err": float(g["abel_abs_err"].max()),
                            "max_cor2_bound_ratio": float(g["cor2_bound_ratio"].max()),
                            "frac_native_suppresses_r1": float((g["obs_dln_r1"] > 0).mean()),
                            "median_obs_dln_r1": float(g["obs_dln_r1"].median()),
                            "median_dln_M": float(g["dln_M"].median()),
                        }
                    )

                y_r1 = g["obs_dln_r1"].to_numpy(dtype=np.float64)
                y_eff = g["obs_dln_eff_r1"].to_numpy(dtype=np.float64)
                y_s2 = g["obs_dln_same_r2"].to_numpy(dtype=np.float64)
                y_d2 = g["obs_dln_dist_r2"].to_numpy(dtype=np.float64)
                fams = g["family"].to_numpy()

                # Timing descriptors + volume CV baseline
                X_tim = g[["dln_M", "delta_B", "iet_cv_native", "sync_cv_native"]].to_numpy(dtype=np.float64)
                pred_tim_r1 = cv_linear_predictor(X_tim, y_r1, fams)
                pred_tim_eff = cv_linear_predictor(X_tim, y_eff, fams)

                predictors_r1 = [
                    ("contact_volume_dlnM", g["dln_M"].to_numpy()),
                    ("timing_plus_volume_cv", pred_tim_r1),
                    ("scalar_mean_mult", g["dln_mult"].to_numpy()),
                    ("rank_spectrum_local_e1", g["pred_dln_local_e1"].to_numpy()),
                    ("twohop_balance_SminusB", g["S_minus_B"].to_numpy()),
                    ("exact_twohop_N2", g["pred_dln_n2"].to_numpy()),
                    ("exact_twohop_master", g["pred_dln_master"].to_numpy()),
                    ("temporal_dmp_si", g["pred_dln_dmp"].to_numpy()),
                ]
                for pname, yp in predictors_r1:
                    m = eval_metrics(y_r1, yp)
                    rows_bench.append(
                        {
                            "level": level,
                            "subset": subset_tag,
                            "target": "mc_r1_total_reach",
                            "ref_model": ref_model,
                            "d_over_mu": d_mult,
                            "p": p,
                            "predictor": pname,
                            **m,
                        }
                    )

                # Normalized cascade efficiency target (separating curvature from contact-volume changes!)
                for pname, yp in [
                    ("contact_volume_dlnM", g["dln_M"].to_numpy()),
                    ("timing_plus_volume_cv", pred_tim_eff),
                    ("scalar_mean_mult", g["dln_mult"].to_numpy()),
                    ("rank_spectrum_local_e1", g["pred_dln_local_e1"].to_numpy()),
                    ("exact_twohop_master", g["pred_dln_master"].to_numpy() - g["dln_M"].to_numpy()),
                    ("temporal_dmp_si", g["pred_dln_dmp"].to_numpy() - g["dln_M"].to_numpy()),
                ]:
                    m = eval_metrics(y_eff, yp)
                    rows_bench.append(
                        {
                            "level": level,
                            "subset": subset_tag,
                            "target": "mc_r1_normalized_efficiency",
                            "ref_model": ref_model,
                            "d_over_mu": d_mult,
                            "p": p,
                            "predictor": pname,
                            **m,
                        }
                    )

                # Multi-hit reinforcement targets (same-partner r=2 and distinct-partner r=2)
                for targ_name, yt in [("mc_same_r2", y_s2), ("mc_dist_r2", y_d2)]:
                    for pname, yp in [
                        ("contact_volume_neg_dlnM", -g["dln_M"].to_numpy()),
                        ("scalar_mean_mult", g["dln_mult"].to_numpy()),
                        ("rank_spectrum_local_e2", g["pred_dln_local_e2"].to_numpy()),
                    ]:
                        m = eval_metrics(yt, yp)
                        rows_bench.append(
                            {
                                "level": level,
                                "subset": subset_tag,
                                "target": targ_name,
                                "ref_model": ref_model,
                                "d_over_mu": d_mult,
                                "p": p,
                                "predictor": pname,
                                **m,
                            }
                        )

    return pd.DataFrame(rows_bench), pd.DataFrame(rows_dom)


def select_stratified_pilot(df_cohort: pd.DataFrame, n_target: int = 36) -> pd.DataFrame:
    """Select n_target stratified streams spanning domains, encodings, and families."""
    rng = np.random.default_rng(20261211)
    # One per family first, prioritizing diverse domains & both dyadic/group encodings
    dedup = df_cohort.drop_duplicates(subset=["family"]).copy()
    chosen = []
    # Ensure group networks are represented
    for _, grp in dedup.groupby("curated_domain"):
        k = max(1, int(round(n_target * len(grp) / len(dedup))))
        take = grp.sample(n=min(k, len(grp)), random_state=20261211)
        chosen.append(take)
    out = pd.concat(chosen, ignore_index=True).drop_duplicates(subset=["dataset_id"])
    if len(out) > n_target:
        out = out.sample(n=n_target, random_state=20261211)
    elif len(out) < n_target:
        rem = dedup[~dedup["dataset_id"].isin(out["dataset_id"])]
        out = pd.concat([out, rem.sample(n=min(n_target - len(out), len(rem)), random_state=20261211)], ignore_index=True)
    return out.reset_index(drop=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 1: Alternative Reference Models Benchmark")
    parser.add_argument("--pilot", action="store_true", help="Run stratified 36-network pilot")
    parser.add_argument("--realizations", type=int, default=10, help="Number of realizations per reference model")
    parser.add_argument("--workers", type=int, default=32, help="Parallel worker processes")
    args = parser.parse_args()

    t_start = pytime.time()
    paths = get_paths()
    proto_path = paths.repo_root / "configs" / "exp_three_programmes_protocol.json"
    proto = json.loads(proto_path.read_text())["experiment_1_alternative_reference_models"]

    idx = build_shard_index(paths.atlas_dir)
    cohort = pd.read_csv(paths.data_dir / "atlas_contagion_165_short.csv")
    cohort = cohort[cohort["dataset_id"].isin(idx)].copy().reset_index(drop=True)
    if args.pilot:
        cohort = select_stratified_pilot(cohort, n_target=proto["pilot_n_networks"])

    print(
        f"[Exp 1] Mode={'PILOT' if args.pilot else 'FULL'} | streams={len(cohort)} "
        f"(families={cohort['family'].nunique()}) | realizations={args.realizations} | workers={args.workers}",
        flush=True,
    )

    # Sort group hypergraphs + heaviest shards FIRST (LPT scheduling) so tail latency is minimized
    cohort["_is_grp"] = (cohort["encoding"] == "group").astype(int)
    cohort = cohort.sort_values(["_is_grp", "events"], ascending=[False, False]).drop(columns=["_is_grp"]).reset_index(drop=True)
    tasks = []
    for i, row in cohort.iterrows():
        tasks.append(
            {
                "dataset_id": str(row["dataset_id"]),
                "shard_path": str(idx[str(row["dataset_id"])]),
                "family": str(row["family"]),
                "curated_domain": str(row["curated_domain"]),
                "n_realizations": int(args.realizations),
                "horizons": list(proto["horizons_d_over_mu"]),
                "p_list": list(proto["transmission_probs"]),
                "bin_ladder": list(proto["redistribution_bin_ladder_over_mu"]),
                "min_swappable_frac": float(proto["redistribution_min_swappable_frac"]),
                "seed": int(proto["rng_seed"]) + 1009 * i,
            }
        )

    # Fast synthetic Numba JIT warmup (<1s) before spawning worker pool
    _tw = np.linspace(0.0, 10.0, 20, dtype=np.float64)
    _pw = np.arange(0, 41, 2, dtype=np.int64)
    _fw = np.array([i % 6 for i in range(40)], dtype=np.int64)
    _fw[1::2] = (_fw[0::2] + 1) % 6
    stream_timing_stats(_tw, _pw, _fw, 6)
    _node_lifetime_mcmc(_tw, _pw, _fw, 6, 1)
    _edge_lifetime_mcmc(_tw, np.arange(20, dtype=np.int64) % 4, 4, 1)
    _dyadic_bin_swaps(np.array([0], np.int64), np.array([20], np.int64), _fw[0::2], _fw[1::2], False, False, np.zeros(6, np.int8), 1)
    _group_bin_swaps(np.array([0], np.int64), np.array([20], np.int64), _pw, _fw, 1)
    extract_source_dyad_counts(_tw, _pw, _fw, 6, 5.0, 0)
    exact_twohop_operator(_tw, _pw, _fw, 6, 5.0, 0, 0.2)
    temporal_dmp_si(_tw, _pw, _fw, 6, 5.0, 0, 0.2)
    contagion_simple(_tw, _pw, _fw, 6, 0.2, 5.0, 0, 1)
    cascade_same_partner_rhit(_tw, _pw, _fw, 6, 0.2, 2, 5.0, np.array([0, 1, 2], np.int64), 1)
    cascade_distinct_partner_rhit(_tw, _pw, _fw, 6, 0.2, 2, 5.0, np.array([0, 1, 2], np.int64), 1)
    print(f"[Exp 1] JIT warmup complete ({pytime.time() - t_start:.1f}s); dispatching {len(tasks)} tasks...", flush=True)

    all_rows: list[dict] = []
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(process_one_network, t): t["dataset_id"] for t in tasks}
        for fut in concurrent.futures.as_completed(futs):
            did = futs[fut]
            res = fut.result()
            all_rows.extend(res)
            done += 1
            if done % 10 == 0 or done == len(tasks) or done <= 5:
                print(f"[Exp 1] Completed {done}/{len(tasks)} ({did}: +{len(res)} rows) [{pytime.time() - t_start:.1f}s]", flush=True)

    df = pd.DataFrame(all_rows)
    bench_df, dom_df = build_benchmark_tables(df)

    suffix = "_pilot" if args.pilot else ""
    out_raw = paths.data_dir / f"exp1_alt_reference_models{suffix}.csv"
    out_bench = paths.data_dir / f"exp1_alt_reference_benchmarks{suffix}.csv"
    out_dom = paths.data_dir / f"exp1_alt_reference_dominance{suffix}.csv"
    out_manifest = paths.data_dir / f"exp1_alt_reference_manifest{suffix}.json"

    df.to_csv(out_raw, index=False)
    bench_df.to_csv(out_bench, index=False)
    dom_df.to_csv(out_dom, index=False)

    # Constraint preservation audit summary
    audit_summary = {}
    for rm, g in df.groupby("ref_model"):
        audit_summary[rm] = {
            "n_rows": int(len(g)),
            "n_streams": int(g["dataset_id"].nunique()),
            "n_families": int(g["family"].nunique()),
            "preserves_global_timestamps_all": bool(g["preserves_global_timestamps"].all()),
            "preserves_node_activity_counts_all": bool(g["preserves_node_activity_counts"].all()),
            "preserves_edge_multiset_all": bool(g["preserves_edge_multiset"].all()),
            "max_node_lifetime_rel_err": float(np.nanmax(g["node_lifetime_rel_err"])),
            "max_edge_lifetime_rel_err": float(np.nanmax(g["edge_lifetime_rel_err"])) if g["edge_lifetime_rel_err"].notna().any() else None,
            "mean_frac_events_randomized": float(g["frac_events_randomized"].mean()),
            "median_frac_events_randomized": float(g["frac_events_randomized"].median()),
            "n_low_freedom_streams_d10": int(g[g["d_over_mu"] == 10.0].drop_duplicates("dataset_id")["low_freedom_flag"].sum()),
        }

    manifest = {
        "mode": "pilot" if args.pilot else "full",
        "elapsed_sec": round(pytime.time() - t_start, 2),
        "n_streams_evaluated": int(df["dataset_id"].nunique()),
        "n_families_evaluated": int(df["family"].nunique()),
        "n_realizations": int(args.realizations),
        "max_abel_identity_err": float(df["abel_abs_err"].max()),
        "max_cor2_bound_ratio": float(df["cor2_bound_ratio"].max()),
        "constraint_audit": audit_summary,
    }
    out_manifest.write_text(json.dumps(manifest, indent=2))

    print("\n================ EXP 1: CONSTRAINT PRESERVATION AUDIT ================")
    print(json.dumps(audit_summary, indent=2))
    print("\n================ EXP 1: DOMINANCE & DISCREPANCY (p=0.20) ================")
    print(dom_df.to_string(index=False))
    print("\n================ EXP 1: FAMILY-LEVEL BENCHMARK (D=10*mu, p=0.20, all_eligible) ================")
    sub = bench_df[
        (bench_df["level"] == "family")
        & (bench_df["subset"] == "all_eligible")
        & (bench_df["d_over_mu"] == 10.0)
        & (bench_df["p"] == 0.20)
        & (bench_df["target"] == "mc_r1_total_reach")
    ]
    print(sub[["ref_model", "predictor", "n", "pearson_r", "spearman_rho", "mae", "cal_slope", "sign_acc"]].to_string(index=False))


if __name__ == "__main__":
    main()
