"""Strict-time (tie-safe) exact two-hop, certified bounds, DMP, and higher-order cascade kernels.

All kernels enforce strict temporal causality ``t_1 < t_2`` across simultaneous timestamp
ties by processing events in constant-timestamp batches ``[e_lo, e_hi)``: all sender
states and probabilities are read from ``t^-`` (strictly before timestamp ``t``) and
committed to ``t^+`` only after all events at timestamp ``t`` have been evaluated.

Unlike legacy 64-node-capped kernels, no arbitrary hyperedge cardinality truncation is
imposed, ensuring exact sandwich validity ``N_2^{exact} <= E[N_{SI}] <= N_{UB}`` on
every pairwise-clique temporal graph including native hypergraphs with ``k > 64`` and
graphs with arbitrary simultaneous timestamp ties.

Separate non-pairwise group-event simulators (``contagion_group_unit_strict``) are
provided for native higher-order networks so pairwise-clique projections and collective
group dynamics are never pooled.
"""
from __future__ import annotations

import numpy as np
from numba import njit

from temporal_curvature.twohop import _rehash_kv


@njit(cache=True)
def contagion_simple_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, seed):
    """Strict-time single-hit SI cascade (independent pairwise exposure; no tie-chaining).

    Returns total infected node count ``N in [1, n]`` including the initial ``source``.
    """
    np.random.seed(seed)
    state = np.zeros(n, np.uint8)
    state[source] = 1
    count = 1

    buf_cap = 256
    new_buf = np.empty(buf_cap, np.int64)

    n_ev = len(seg_t)
    e = 0
    while e < n_ev:
        t_cur = seg_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and seg_t[e_hi] == t_cur:
            e_hi += 1

        n_new = 0
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            if b - a < 2:
                continue
            pressure = 0
            for k in range(a, b):
                if state[seg_flat[k]] != 0:
                    pressure += 1
            if pressure > 0:
                prob = 1.0 - (1.0 - p) ** pressure
                for k in range(a, b):
                    node = seg_flat[k]
                    if state[node] == 0 and np.random.random() < prob:
                        if n_new >= buf_cap:
                            buf_cap <<= 1
                            tmp = np.empty(buf_cap, np.int64)
                            for q in range(n_new):
                                tmp[q] = new_buf[q]
                            new_buf = tmp
                        new_buf[n_new] = node
                        n_new += 1

        for q in range(n_new):
            u = new_buf[q]
            if state[u] == 0:
                state[u] = 1
                count += 1

        e = e_hi

    return count


@njit(cache=True)
def contagion_group_unit_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, seed, mode):
    """Strict-time non-pairwise higher-order group-event SI cascade.

    Parameters
    ----------
    mode : int
        ``0`` = group-unit saturating contagion (any event with >= 1 active member
        transmits with flat group probability ``p`` regardless of infected count ``m``).
        ``1`` = higher-order quorum contagion (dyads ``k=2`` transmit with ``p`` when
        1 member is active; hyperedges ``k>=3`` require ``>= 2`` active members to
        trigger group transmission ``1 - (1-p)^m``).
    """
    np.random.seed(seed)
    state = np.zeros(n, np.uint8)
    state[source] = 1
    count = 1

    buf_cap = 256
    new_buf = np.empty(buf_cap, np.int64)

    n_ev = len(seg_t)
    e = 0
    while e < n_ev:
        t_cur = seg_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and seg_t[e_hi] == t_cur:
            e_hi += 1

        n_new = 0
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            sz = b - a
            if sz < 2:
                continue
            pressure = 0
            for k in range(a, b):
                if state[seg_flat[k]] != 0:
                    pressure += 1
            if pressure == 0:
                continue
            if mode == 0:
                prob = p
            else:
                if sz >= 3 and pressure < 2:
                    continue
                prob = 1.0 - (1.0 - p) ** pressure
            for k in range(a, b):
                node = seg_flat[k]
                if state[node] == 0 and np.random.random() < prob:
                    if n_new >= buf_cap:
                        buf_cap <<= 1
                        tmp = np.empty(buf_cap, np.int64)
                        for q in range(n_new):
                            tmp[q] = new_buf[q]
                        new_buf = tmp
                    new_buf[n_new] = node
                    n_new += 1

        for q in range(n_new):
            u = new_buf[q]
            if state[u] == 0:
                state[u] = 1
                count += 1

        e = e_hi

    return count


@njit(cache=True)
def exact_twohop_and_bounds_strict(seg_t, seg_ptr, seg_flat, n, deadline, source, p, max_pair_ops=50000000):
    """Fused strict-time exact 1-hop, 2-hop, tree, 3-hop bound & certified SI upper bound.

    Processes constant-timestamp batches ``[e_lo, e_hi)`` reading all sender states from
    ``t^-`` before applying updates, guaranteeing zero instantaneous multi-hop chaining
    within ties and zero hyperedge cardinality truncation. Returns all ``NaN`` if the
    directed pair-operation budget ``max_pair_ops`` is exceeded (flagged as
    ``computationally_unresolved`` by the caller).

    Returns
    -------
    tuple of 9 floats
        ``(m1_raw, g1_sat, g2_tree_raw, g2_net_exact, g3_tree_bound,
           n2_exact, n_ub_tight, n_ub_f, n_ub_a)``
        where ``n2_exact = 1 + g1_sat + g2_net_exact`` and all ``n_*`` include ``source``.
    """
    u1 = np.zeros(n, np.float64)
    prod_q2_live = np.ones(n, np.float64)
    bar_f = np.zeros(n, np.float64)
    bar_a = np.zeros(n, np.float64)
    bar_a[source] = 1.0
    u2_running = np.zeros(n, np.float64)

    # Sparse per-batch snapshot indexing (zero O(n) clearing per timestamp!)
    batch_stamp = np.zeros(n, np.int64)
    node_bidx = np.zeros(n, np.int64)
    cur_stamp = np.int64(0)

    b_cap = 256
    b_u1 = np.empty(b_cap, np.float64)
    b_p2 = np.empty(b_cap, np.float64)
    b_f = np.empty(b_cap, np.float64)
    b_a = np.empty(b_cap, np.float64)
    b_u2r = np.empty(b_cap, np.float64)

    # Dynamic L1 hash table for exact cumulative T_{jl}(t)
    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used_keys = np.empty(cap, np.int64)
    n_used = 0

    # Sparse touched-node tracking for O(touched) final reduction
    touched = np.empty(min(n, 131072), np.int64)
    n_touched = 0
    seen = np.zeros(n, np.uint8)
    seen[source] = 1

    m1_raw = 0.0
    g2_tree_raw = 0.0
    g3_tree_bound = 0.0
    pair_ops = np.int64(0)

    n_ev = len(seg_t)
    pair_ops = np.int64(0)
    e = 0
    while e < n_ev:
        t_cur = seg_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and seg_t[e_hi] == t_cur:
            e_hi += 1

        # Quick skip if no event in the entire timestamp batch touches any active node
        any_active = False
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            if b - a < 2:
                continue
            for k in range(a, b):
                if bar_a[seg_flat[k]] > 1e-15:
                    any_active = True
                    break
            if any_active:
                break

        if not any_active:
            e = e_hi
            continue

        # Snapshot t^- states for all unique nodes appearing in active events of this batch
        cur_stamp += 1
        nb = 0
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            if b - a < 2:
                continue
            ev_act = False
            for k in range(a, b):
                if bar_a[seg_flat[k]] > 1e-15:
                    ev_act = True
                    break
            if not ev_act:
                continue
            for k in range(a, b):
                u = seg_flat[k]
                if batch_stamp[u] != cur_stamp:
                    batch_stamp[u] = cur_stamp
                    if nb >= b_cap:
                        b_cap <<= 1
                        nu1 = np.empty(b_cap, np.float64)
                        np2 = np.empty(b_cap, np.float64)
                        nf = np.empty(b_cap, np.float64)
                        na = np.empty(b_cap, np.float64)
                        nu2r = np.empty(b_cap, np.float64)
                        for q in range(nb):
                            nu1[q] = b_u1[q]
                            np2[q] = b_p2[q]
                            nf[q] = b_f[q]
                            na[q] = b_a[q]
                            nu2r[q] = b_u2r[q]
                        b_u1, b_p2, b_f, b_a, b_u2r = nu1, np2, nf, na, nu2r
                    node_bidx[u] = nb
                    b_u1[nb] = u1[u]
                    b_p2[nb] = 1.0 - prod_q2_live[u]
                    b_f[nb] = bar_f[u]
                    b_a[nb] = bar_a[u]
                    b_u2r[nb] = u2_running[u]
                    nb += 1

        # Process all events in [e, e_hi) reading sender states strictly from t^-
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            sz = b - a
            if sz < 2:
                continue
            # Check if event had any node snapshotted with positive t^- activity
            ev_act = False
            for k in range(a, b):
                u = seg_flat[k]
                if batch_stamp[u] == cur_stamp and b_a[node_bidx[u]] > 1e-15:
                    ev_act = True
                    break
            if not ev_act:
                continue

            for k1 in range(a, b):
                j = seg_flat[k1]
                bi_j = node_bidx[j]
                aj = b_a[bi_j]
                if aj <= 1e-15:
                    continue
                pair_ops += np.int64(sz)
                if pair_ops > max_pair_ops:
                    nan_v = np.nan
                    return nan_v, nan_v, nan_v, nan_v, nan_v, nan_v, nan_v, nan_v, nan_v
                uj = b_u1[bi_j]
                u2j = b_u2r[bi_j]
                f_in_j = b_p2[bi_j] + b_f[bi_j]
                if f_in_j > 1.0:
                    f_in_j = 1.0

                for k2 in range(a, b):
                    if k1 == k2:
                        continue
                    l = seg_flat[k2]
                    if l == source or l == j:
                        continue

                    al = bar_a[l]
                    inc_a = aj if aj < (1.0 - al) else (1.0 - al)
                    if inc_a > 0.0:
                        bar_a[l] = al + p * inc_a
                        if seen[l] == 0:
                            seen[l] = 1
                            if n_touched < len(touched):
                                touched[n_touched] = l
                                n_touched += 1

                    if j == source:
                        m1_raw += p
                        u1[l] = 1.0 - (1.0 - u1[l]) * (1.0 - p)
                        if seen[l] == 0:
                            seen[l] = 1
                            if n_touched < len(touched):
                                touched[n_touched] = l
                                n_touched += 1
                        continue

                    if f_in_j > 1e-15:
                        fl = bar_f[l]
                        inc_f = f_in_j if f_in_j < (1.0 - fl) else (1.0 - fl)
                        if inc_f > 0.0:
                            bar_f[l] = fl + p * inc_f
                            if seen[l] == 0:
                                seen[l] = 1
                                if n_touched < len(touched):
                                    touched[n_touched] = l
                                    n_touched += 1

                    if u2j > 1e-15:
                        g3_tree_bound += u2j * p

                    if uj > 1e-15:
                        g2_tree_raw += uj * p
                        if (n_used + 1) * 2 >= cap:
                            cap <<= 1
                            mask = cap - 1
                            keys, vals, used_keys = _rehash_kv(keys, vals, used_keys, n_used, cap)
                        key = np.int64(j) * np.int64(n) + np.int64(l)
                        h = ((key * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                        while True:
                            kk = keys[h]
                            if kk == key:
                                old_t = vals[h]
                                new_t = (1.0 - p) * old_t + p * uj
                                if new_t > 0.999999999999:
                                    new_t = 0.999999999999
                                vals[h] = new_t
                                u2_running[l] += new_t - old_t
                                denom = 1.0 - old_t
                                if denom > 1e-12:
                                    prod_q2_live[l] *= (1.0 - new_t) / denom
                                break
                            elif kk == -1:
                                keys[h] = key
                                new_t = p * uj
                                if new_t > 0.999999999999:
                                    new_t = 0.999999999999
                                vals[h] = new_t
                                used_keys[n_used] = h
                                n_used += 1
                                u2_running[l] += new_t
                                prod_q2_live[l] *= 1.0 - new_t
                                if seen[l] == 0:
                                    seen[l] = 1
                                    if n_touched < len(touched):
                                        touched[n_touched] = l
                                        n_touched += 1
                                break
                            h = (h + 1) & mask

        e = e_hi

    # Final exact reduction (recompute prod_q2 directly from hash table to avoid drift)
    prod_q2 = np.ones(n, np.float64)
    for idx in range(n_used):
        slot = used_keys[idx]
        l = keys[slot] % n
        t_jl = vals[slot]
        if t_jl > 1.0:
            t_jl = 1.0
        prod_q2[l] *= 1.0 - t_jl

    g1_sat = 0.0
    g2_net_exact = 0.0
    n2_exact = 1.0
    n_ub_tight = 1.0
    n_ub_f = 1.0
    n_ub_a = 1.0

    if n_touched < len(touched):
        for idx in range(n_touched):
            l = touched[idx]
            u1_l = u1[l]
            g1_sat += u1_l
            g2_l = (1.0 - u1_l) * (1.0 - prod_q2[l])
            g2_net_exact += g2_l
            p2 = u1_l + g2_l
            ub_f = p2 + bar_f[l]
            if ub_f > 1.0:
                ub_f = 1.0
            ub_a = bar_a[l]
            if ub_a > 1.0:
                ub_a = 1.0
            ub = ub_f if ub_f < ub_a else ub_a
            if ub < p2:
                ub = p2
            n2_exact += p2
            n_ub_tight += ub
            n_ub_f += ub_f
            n_ub_a += ub_a
    else:
        for l in range(n):
            if l == source:
                continue
            u1_l = u1[l]
            g1_sat += u1_l
            g2_l = (1.0 - u1_l) * (1.0 - prod_q2[l])
            g2_net_exact += g2_l
            p2 = u1_l + g2_l
            ub_f = p2 + bar_f[l]
            if ub_f > 1.0:
                ub_f = 1.0
            ub_a = bar_a[l]
            if ub_a > 1.0:
                ub_a = 1.0
            ub = ub_f if ub_f < ub_a else ub_a
            if ub < p2:
                ub = p2
            n2_exact += p2
            n_ub_tight += ub
            n_ub_f += ub_f
            n_ub_a += ub_a

    return (
        m1_raw,
        g1_sat,
        g2_tree_raw,
        g2_net_exact,
        g3_tree_bound,
        n2_exact,
        n_ub_tight,
        n_ub_f,
        n_ub_a,
    )


@njit(cache=True)
def temporal_dmp_si_strict(seg_t, seg_ptr, seg_flat, n, deadline, source, p, max_pair_ops=50000000):
    """Strict-time event-driven Temporal DMP (Koher et al., PRX 2019) for SI spreading.

    Buffers all cavity-probability updates within a constant-timestamp batch ``[e_lo, e_hi)``
    reading strictly from ``t^-`` survival probabilities and reverse messages, then commits
    at ``t^+``. No 64-node hyperedge truncation; returns ``NaN`` if ``max_pair_ops`` exceeded.
    """
    surv = np.ones(n, np.float64)
    surv[source] = 0.0

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used = np.empty(cap, np.int64)
    n_used = 0

    touched = np.empty(min(n, 131072), np.int64)
    n_touched = 0
    seen = np.zeros(n, np.uint8)
    seen[source] = 1

    # Dynamic batch update buffers
    u_cap = 512
    upd_j = np.empty(u_cap, np.int64)
    upd_l = np.empty(u_cap, np.int64)
    upd_pcav = np.empty(u_cap, np.float64)

    n_ev = len(seg_t)
    pair_ops = np.int64(0)
    e = 0
    while e < n_ev:
        t_cur = seg_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and seg_t[e_hi] == t_cur:
            e_hi += 1

        # Phase 1: gather all active directed contacts reading ONLY t^- surv & t^- reverse T
        nu = 0
        for idx in range(e, e_hi):
            a = seg_ptr[idx]
            b = seg_ptr[idx + 1]
            if b - a < 2:
                continue
            any_inf = False
            for k in range(a, b):
                if surv[seg_flat[k]] < 1.0 - 1e-15:
                    any_inf = True
                    break
            if not any_inf:
                continue

            for k1 in range(a, b):
                j = seg_flat[k1]
                sj = surv[j]
                if sj >= 1.0 - 1e-15:
                    continue
                pair_ops += np.int64(b - a)
                if pair_ops > max_pair_ops:
                    return np.nan
                for k2 in range(a, b):
                    if k1 == k2:
                        continue
                    l = seg_flat[k2]
                    if l == source or l == j:
                        continue
                    if j == source:
                        p_cav = 1.0
                    else:
                        rkey = np.int64(l) * np.int64(n) + np.int64(j)
                        rh = ((rkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                        t_rev = 0.0
                        while True:
                            kk = keys[rh]
                            if kk == rkey:
                                t_rev = vals[rh]
                                break
                            elif kk == -1:
                                break
                            rh = (rh + 1) & mask
                        denom = 1.0 - t_rev
                        if denom > 1e-12:
                            s_cav = sj / denom
                            if s_cav > 1.0:
                                s_cav = 1.0
                            p_cav = 1.0 - s_cav
                        else:
                            p_cav = 1.0 - sj
                    if p_cav <= 1e-15:
                        continue
                    if nu >= u_cap:
                        u_cap <<= 1
                        nj = np.empty(u_cap, np.int64)
                        nl = np.empty(u_cap, np.int64)
                        npv = np.empty(u_cap, np.float64)
                        for q in range(nu):
                            nj[q] = upd_j[q]
                            nl[q] = upd_l[q]
                            npv[q] = upd_pcav[q]
                        upd_j, upd_l, upd_pcav = nj, nl, npv
                    upd_j[nu] = j
                    upd_l[nu] = l
                    upd_pcav[nu] = p_cav
                    nu += 1

        # Phase 2: commit all updates for timestamp t_cur at t^+
        for q in range(nu):
            j = upd_j[q]
            l = upd_l[q]
            p_cav = upd_pcav[q]
            if (n_used + 1) * 2 >= cap:
                cap <<= 1
                mask = cap - 1
                keys, vals, used = _rehash_kv(keys, vals, used, n_used, cap)
            fkey = np.int64(j) * np.int64(n) + np.int64(l)
            fh = ((fkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
            while True:
                kk = keys[fh]
                if kk == fkey:
                    old_t = vals[fh]
                    new_t = (1.0 - p) * old_t + p * p_cav
                    if new_t > 0.999999999999:
                        new_t = 0.999999999999
                    vals[fh] = new_t
                    surv[l] *= (1.0 - new_t) / max(1.0 - old_t, 1e-12)
                    break
                elif kk == -1:
                    keys[fh] = fkey
                    new_t = p * p_cav
                    if new_t > 0.999999999999:
                        new_t = 0.999999999999
                    vals[fh] = new_t
                    used[n_used] = fh
                    n_used += 1
                    surv[l] *= 1.0 - new_t
                    if seen[l] == 0:
                        seen[l] = 1
                        if n_touched < len(touched):
                            touched[n_touched] = l
                            n_touched += 1
                    break
                fh = (fh + 1) & mask

        e = e_hi

    reach = 1.0
    if n_touched < len(touched):
        for i in range(n_touched):
            sv = surv[touched[i]]
            if sv < 0.0:
                sv = 0.0
            elif sv > 1.0:
                sv = 1.0
            reach += 1.0 - sv
    else:
        for node in range(n):
            if node != source:
                sv = surv[node]
                if sv < 0.0:
                    sv = 0.0
                elif sv > 1.0:
                    sv = 1.0
                reach += 1.0 - sv
    return reach


@njit(cache=True)
def contagion_simple_hetero_strict(ev_t, ev_src, ev_dst, ev_p, n, deadline, source, seed):
    """Strict-time directed SI cascade with heterogeneous per-contact probabilities ``p_e``.

    Processes constant-timestamp batches ``[e_lo, e_hi)`` reading sender states strictly
    from ``t^-`` and committing newly infected targets at ``t^+``. Works for arbitrary
    asymmetric directed link reliabilities ``p_{j->l} != p_{l->j}`` (undirected links are
    represented by emitting both directed edges at the same timestamp).
    """
    np.random.seed(seed)
    state = np.zeros(n, np.uint8)
    state[source] = 1
    count = 1

    buf_cap = 256
    new_buf = np.empty(buf_cap, np.int64)

    n_ev = len(ev_t)
    e = 0
    while e < n_ev:
        t_cur = ev_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and ev_t[e_hi] == t_cur:
            e_hi += 1

        n_new = 0
        for idx in range(e, e_hi):
            j = ev_src[idx]
            l = ev_dst[idx]
            if j == l or state[j] == 0 or state[l] != 0:
                continue
            pe = ev_p[idx]
            if pe <= 0.0:
                continue
            if pe >= 1.0 or np.random.random() < pe:
                if n_new >= buf_cap:
                    buf_cap <<= 1
                    tmp = np.empty(buf_cap, np.int64)
                    for q in range(n_new):
                        tmp[q] = new_buf[q]
                    new_buf = tmp
                new_buf[n_new] = l
                n_new += 1

        for q in range(n_new):
            u = new_buf[q]
            if state[u] == 0:
                state[u] = 1
                count += 1

        e = e_hi

    return count


@njit(cache=True)
def exact_twohop_and_bounds_hetero_strict(ev_t, ev_src, ev_dst, ev_p, n, deadline, source):
    """Exact strict-time 1-hop, 2-hop, and certified SI upper bound for heterogeneous ``p_e``.

    For a directed temporal contact stream ``(t_e, j_e -> l_e, p_e)`` sorted by ``t_e``:
      * Exact 1-hop: ``u_1(l, t^+) = 1 - (1 - u_1(l, t^-)) * prod_{e=(i->l,t)} (1 - p_e)``
      * Exact 2-hop: ``T_{jl}(t^+) = (1 - p_e) * T_{jl}(t^-) + p_e * u_1(j, t^-)``
      * Rigorous certified upper bounds ``bar_A`` and ``P_{<=2} + bar_F`` hold by Fréchet
        monotonicity across arbitrary heterogeneous ``p_e in [0, 1]`` and simultaneous ties.

    Returns
    -------
    tuple of 9 floats
        ``(m1_raw, g1_sat, g2_tree_raw, g2_net_exact, g3_tree_bound,
           n2_exact, n_ub_tight, n_ub_f, n_ub_a)``
    """
    u1 = np.zeros(n, np.float64)
    prod_q2_live = np.ones(n, np.float64)
    bar_f = np.zeros(n, np.float64)
    bar_a = np.zeros(n, np.float64)
    bar_a[source] = 1.0
    u2_running = np.zeros(n, np.float64)

    batch_stamp = np.zeros(n, np.int64)
    node_bidx = np.zeros(n, np.int64)
    cur_stamp = np.int64(0)

    b_cap = 256
    b_u1 = np.empty(b_cap, np.float64)
    b_p2 = np.empty(b_cap, np.float64)
    b_f = np.empty(b_cap, np.float64)
    b_a = np.empty(b_cap, np.float64)
    b_u2r = np.empty(b_cap, np.float64)

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used_keys = np.empty(cap, np.int64)
    n_used = 0

    m1_raw = 0.0
    g2_tree_raw = 0.0
    g3_tree_bound = 0.0

    n_ev = len(ev_t)
    e = 0
    while e < n_ev:
        t_cur = ev_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and ev_t[e_hi] == t_cur:
            e_hi += 1

        # Snapshot t^- states of all senders appearing in this constant-timestamp batch
        cur_stamp += 1
        nb = 0
        for idx in range(e, e_hi):
            j = ev_src[idx]
            if batch_stamp[j] != cur_stamp:
                batch_stamp[j] = cur_stamp
                if nb >= b_cap:
                    b_cap <<= 1
                    nu1 = np.empty(b_cap, np.float64)
                    np2 = np.empty(b_cap, np.float64)
                    nf = np.empty(b_cap, np.float64)
                    na = np.empty(b_cap, np.float64)
                    nu2r = np.empty(b_cap, np.float64)
                    for q in range(nb):
                        nu1[q] = b_u1[q]
                        np2[q] = b_p2[q]
                        nf[q] = b_f[q]
                        na[q] = b_a[q]
                        nu2r[q] = b_u2r[q]
                    b_u1, b_p2, b_f, b_a, b_u2r = nu1, np2, nf, na, nu2r
                node_bidx[j] = nb
                b_u1[nb] = u1[j]
                b_p2[nb] = 1.0 - prod_q2_live[j]
                b_f[nb] = bar_f[j]
                b_a[nb] = bar_a[j]
                b_u2r[nb] = u2_running[j]
                nb += 1

        for idx in range(e, e_hi):
            j = ev_src[idx]
            l = ev_dst[idx]
            pe = ev_p[idx]
            if j == l or l == source or pe <= 0.0:
                continue
            if pe > 1.0:
                pe = 1.0
            bi_j = node_bidx[j]
            aj = b_a[bi_j]
            if aj <= 1e-15:
                continue

            al = bar_a[l]
            inc_a = aj if aj < (1.0 - al) else (1.0 - al)
            if inc_a > 0.0:
                bar_a[l] = al + pe * inc_a

            if j == source:
                m1_raw += pe
                u1[l] = 1.0 - (1.0 - u1[l]) * (1.0 - pe)
                continue

            f_in_j = b_p2[bi_j] + b_f[bi_j]
            if f_in_j > 1.0:
                f_in_j = 1.0
            if f_in_j > 1e-15:
                fl = bar_f[l]
                inc_f = f_in_j if f_in_j < (1.0 - fl) else (1.0 - fl)
                if inc_f > 0.0:
                    bar_f[l] = fl + pe * inc_f

            u2j = b_u2r[bi_j]
            if u2j > 1e-15:
                g3_tree_bound += u2j * pe

            uj = b_u1[bi_j]
            if uj > 1e-15:
                g2_tree_raw += uj * pe
                if (n_used + 1) * 2 >= cap:
                    cap <<= 1
                    mask = cap - 1
                    keys, vals, used_keys = _rehash_kv(keys, vals, used_keys, n_used, cap)
                key = np.int64(j) * np.int64(n) + np.int64(l)
                h = ((key * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                while True:
                    kk = keys[h]
                    if kk == key:
                        old_t = vals[h]
                        new_t = (1.0 - pe) * old_t + pe * uj
                        if new_t > 0.999999999999:
                            new_t = 0.999999999999
                        vals[h] = new_t
                        u2_running[l] += new_t - old_t
                        denom = 1.0 - old_t
                        if denom > 1e-12:
                            prod_q2_live[l] *= (1.0 - new_t) / denom
                        break
                    elif kk == -1:
                        keys[h] = key
                        new_t = pe * uj
                        if new_t > 0.999999999999:
                            new_t = 0.999999999999
                        vals[h] = new_t
                        used_keys[n_used] = h
                        n_used += 1
                        u2_running[l] += new_t
                        prod_q2_live[l] *= 1.0 - new_t
                        break
                    h = (h + 1) & mask

        e = e_hi

    prod_q2 = np.ones(n, np.float64)
    for idx in range(n_used):
        slot = used_keys[idx]
        l = keys[slot] % n
        t_jl = vals[slot]
        if t_jl > 1.0:
            t_jl = 1.0
        prod_q2[l] *= 1.0 - t_jl

    g1_sat = 0.0
    g2_net_exact = 0.0
    n2_exact = 1.0
    n_ub_tight = 1.0
    n_ub_f = 1.0
    n_ub_a = 1.0
    for l in range(n):
        if l == source:
            continue
        u1_l = u1[l]
        g1_sat += u1_l
        g2_l = (1.0 - u1_l) * (1.0 - prod_q2[l])
        g2_net_exact += g2_l
        p2 = u1_l + g2_l
        ub_f = p2 + bar_f[l]
        if ub_f > 1.0:
            ub_f = 1.0
        ub_a = bar_a[l]
        if ub_a > 1.0:
            ub_a = 1.0
        ub = ub_f if ub_f < ub_a else ub_a
        if ub < p2:
            ub = p2
        n2_exact += p2
        n_ub_tight += ub
        n_ub_f += ub_f
        n_ub_a += ub_a

    return (
        m1_raw,
        g1_sat,
        g2_tree_raw,
        g2_net_exact,
        g3_tree_bound,
        n2_exact,
        n_ub_tight,
        n_ub_f,
        n_ub_a,
    )


@njit(cache=True)
def temporal_dmp_si_hetero_strict(ev_t, ev_src, ev_dst, ev_p, n, deadline, source):
    """Strict-time event-driven Temporal DMP for directed heterogeneous-probability contacts."""
    surv = np.ones(n, np.float64)
    surv[source] = 0.0

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used = np.empty(cap, np.int64)
    n_used = 0

    u_cap = 512
    upd_j = np.empty(u_cap, np.int64)
    upd_l = np.empty(u_cap, np.int64)
    upd_p = np.empty(u_cap, np.float64)
    upd_pcav = np.empty(u_cap, np.float64)

    n_ev = len(ev_t)
    e = 0
    while e < n_ev:
        t_cur = ev_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and ev_t[e_hi] == t_cur:
            e_hi += 1

        nu = 0
        for idx in range(e, e_hi):
            j = ev_src[idx]
            l = ev_dst[idx]
            pe = ev_p[idx]
            if j == l or l == source or pe <= 0.0:
                continue
            if pe > 1.0:
                pe = 1.0
            sj = surv[j]
            if sj >= 1.0 - 1e-15:
                continue
            if j == source:
                p_cav = 1.0
            else:
                rkey = np.int64(l) * np.int64(n) + np.int64(j)
                rh = ((rkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                t_rev = 0.0
                while True:
                    kk = keys[rh]
                    if kk == rkey:
                        t_rev = vals[rh]
                        break
                    elif kk == -1:
                        break
                    rh = (rh + 1) & mask
                denom = 1.0 - t_rev
                if denom > 1e-12:
                    s_cav = sj / denom
                    if s_cav > 1.0:
                        s_cav = 1.0
                    p_cav = 1.0 - s_cav
                else:
                    p_cav = 1.0 - sj
            if p_cav <= 1e-15:
                continue
            if nu >= u_cap:
                u_cap <<= 1
                nj = np.empty(u_cap, np.int64)
                nl = np.empty(u_cap, np.int64)
                np_e = np.empty(u_cap, np.float64)
                npv = np.empty(u_cap, np.float64)
                for q in range(nu):
                    nj[q] = upd_j[q]
                    nl[q] = upd_l[q]
                    np_e[q] = upd_p[q]
                    npv[q] = upd_pcav[q]
                upd_j, upd_l, upd_p, upd_pcav = nj, nl, np_e, npv
            upd_j[nu] = j
            upd_l[nu] = l
            upd_p[nu] = pe
            upd_pcav[nu] = p_cav
            nu += 1

        for q in range(nu):
            j = upd_j[q]
            l = upd_l[q]
            pe = upd_p[q]
            p_cav = upd_pcav[q]
            if (n_used + 1) * 2 >= cap:
                cap <<= 1
                mask = cap - 1
                keys, vals, used = _rehash_kv(keys, vals, used, n_used, cap)
            fkey = np.int64(j) * np.int64(n) + np.int64(l)
            fh = ((fkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
            while True:
                kk = keys[fh]
                if kk == fkey:
                    old_t = vals[fh]
                    new_t = (1.0 - pe) * old_t + pe * p_cav
                    if new_t > 0.999999999999:
                        new_t = 0.999999999999
                    vals[fh] = new_t
                    surv[l] *= (1.0 - new_t) / max(1.0 - old_t, 1e-12)
                    break
                elif kk == -1:
                    keys[fh] = fkey
                    new_t = pe * p_cav
                    if new_t > 0.999999999999:
                        new_t = 0.999999999999
                    vals[fh] = new_t
                    used[n_used] = fh
                    n_used += 1
                    surv[l] *= 1.0 - new_t
                    break
                fh = (fh + 1) & mask

        e = e_hi

    reach = 1.0
    for node in range(n):
        if node != source:
            sv = surv[node]
            if sv < 0.0:
                sv = 0.0
            elif sv > 1.0:
                sv = 1.0
            reach += 1.0 - sv
    return reach


def certified_envelope_hetero_strict(
    ev_t: np.ndarray,
    ev_src: np.ndarray,
    ev_dst: np.ndarray,
    ev_p_lo: np.ndarray,
    ev_p_hi: np.ndarray,
    n: int,
    deadline: float,
    source: int,
) -> tuple[float, float]:
    """Monotonicity-certified reach envelope ``[N_2(p_lo), N_UB(p_hi)]`` under link uncertainty.

    Because expected SI reach ``E[N_SI(p)]`` is sample-path monotone in every edge probability
    ``p_e``, evaluating the exact 2-hop lower bound at ``p_lo`` and the certified upper bound
    at ``p_hi`` guarantees ``L <= E[N_SI(p)] <= H`` for every ``p in [p_lo, p_hi]``.
    """
    res_lo = exact_twohop_and_bounds_hetero_strict(ev_t, ev_src, ev_dst, ev_p_lo, n, deadline, source)
    res_hi = exact_twohop_and_bounds_hetero_strict(ev_t, ev_src, ev_dst, ev_p_hi, n, deadline, source)
    return float(res_lo[5]), float(res_hi[6])


def certify_policy_ordering(lo_a: float, hi_a: float, lo_b: float, hi_b: float) -> int:
    """Return ``+1`` if ``B`` is certified strictly better than ``A`` (``lo_b > hi_a``),
    ``-1`` if ``A`` is certified strictly better than ``B`` (``lo_a > hi_b``), else ``0``."""
    if lo_b > hi_a:
        return 1
    if lo_a > hi_b:
        return -1
    return 0

