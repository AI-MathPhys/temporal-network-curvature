"""Graph-exact two-hop reachability, certified SI sandwich bounds, DMP, and cascade simulators."""
from __future__ import annotations

import math
import numpy as np
from numba import njit


@njit(cache=True)
def _rehash_kv(keys, vals, used, n_used, new_cap):
    new_keys = np.full(new_cap, -1, np.int64)
    new_vals = np.zeros(new_cap, np.float64)
    new_used = np.empty(new_cap, np.int64)
    nmask = new_cap - 1
    for i in range(n_used):
        slot = used[i]
        k = keys[slot]
        v = vals[slot]
        h = ((k * np.int64(11400714819323198485)) >> np.int64(24)) & nmask
        while new_keys[h] != -1:
            h = (h + 1) & nmask
        new_keys[h] = k
        new_vals[h] = v
        new_used[i] = h
    return new_keys, new_vals, new_used


@njit(cache=True)
def exact_twohop_operator(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    """Graph-exact first-exposure-time conditioned two-hop reachability operator.

    For every ordered intermediary->target pair ``(j, l)`` with ``j != source``,
    ``l != source``, ``l != j``, updates cumulative two-hop transmission
    ``T_{jl}(t_e^+) = (1 - p) * T_{jl}(t_e^-) + p * u_1(j, t_e^-)``.
    Exact on every fixed pairwise temporal graph, including graphs with cycles.

    Returns ``(m1_raw, g1_sat, g2_tree_raw, g2_net_exact, g3_tree_bound)``.
    """
    u1 = np.zeros(n, np.float64)
    u2_running = np.zeros(n, np.float64)

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used_keys = np.empty(cap, np.int64)
    n_used = 0

    m1_raw = 0.0
    g2_tree_raw = 0.0
    g3_tree_bound = 0.0

    touched_u1 = np.empty(min(n, 65536), np.int64)
    n_tu1 = 0
    seen_u1 = np.zeros(n, np.uint8)

    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a = seg_ptr[e]
        b = seg_ptr[e + 1]
        if b - a < 2:
            continue

        has_src = False
        for k in range(a, b):
            if seg_flat[k] == source:
                has_src = True
                break

        for k1 in range(a, b):
            j = seg_flat[k1]
            if j == source:
                continue
            u2j = u2_running[j]
            uj = u1[j]
            if uj <= 1e-15 and u2j <= 1e-15:
                continue
            for k2 in range(a, b):
                l = seg_flat[k2]
                if l == source or l == j:
                    continue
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
                            vals[h] = new_t
                            u2_running[l] += new_t - old_t
                            break
                        elif kk == -1:
                            keys[h] = key
                            new_t = p * uj
                            vals[h] = new_t
                            used_keys[n_used] = h
                            n_used += 1
                            u2_running[l] += new_t
                            break
                        h = (h + 1) & mask

        if has_src:
            for k in range(a, b):
                u = seg_flat[k]
                if u != source:
                    m1_raw += p
                    u1[u] = 1.0 - (1.0 - u1[u]) * (1.0 - p)
                    if seen_u1[u] == 0:
                        seen_u1[u] = 1
                        if n_tu1 < len(touched_u1):
                            touched_u1[n_tu1] = u
                            n_tu1 += 1

    prod_q2 = np.ones(n, np.float64)
    touched_l = np.empty(n_used + 1, np.int64)
    n_tl = 0
    seen_l = np.zeros(n, np.uint8)
    for idx in range(n_used):
        slot = used_keys[idx]
        l = keys[slot] % n
        t_jl = vals[slot]
        if t_jl > 1.0:
            t_jl = 1.0
        prod_q2[l] *= 1.0 - t_jl
        if seen_l[l] == 0:
            seen_l[l] = 1
            touched_l[n_tl] = l
            n_tl += 1

    g1_sat = 0.0
    if n_tu1 < len(touched_u1):
        for i in range(n_tu1):
            g1_sat += u1[touched_u1[i]]
    else:
        for node in range(n):
            if node != source:
                g1_sat += u1[node]

    g2_net_exact = 0.0
    for i in range(n_tl):
        l = touched_l[i]
        g2_net_exact += (1.0 - u1[l]) * (1.0 - prod_q2[l])

    return m1_raw, g1_sat, g2_tree_raw, g2_net_exact, g3_tree_bound


@njit(cache=True)
def exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    """Exact two-hop lower bound ``N_2`` and Boole-monotone certified upper bound ``N_UB >= E[N_SI]``.

    Returns ``(n2_exact, n_ub_tight, n_ub_f, n_ub_a)``.
    """
    u1 = np.zeros(n, np.float64)
    prod_q2_live = np.ones(n, np.float64)
    bar_f = np.zeros(n, np.float64)
    bar_a = np.zeros(n, np.float64)
    bar_a[source] = 1.0

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used_keys = np.empty(cap, np.int64)
    n_used = 0

    touched = np.empty(min(n, 131072), np.int64)
    n_touched = 0
    seen = np.zeros(n, np.uint8)
    seen[source] = 1

    snap_u1 = np.empty(64, np.float64)
    snap_p2 = np.empty(64, np.float64)
    snap_f = np.empty(64, np.float64)
    snap_a = np.empty(64, np.float64)

    n_ev = len(seg_t)
    e = 0
    while e < n_ev:
        if seg_t[e] > deadline:
            break
        a = seg_ptr[e]
        b = seg_ptr[e + 1]
        sz = b - a
        e += 1
        if sz < 2:
            continue
        use_sz = sz if sz <= 64 else 64

        has_src = False
        any_active = False
        for k in range(use_sz):
            u = seg_flat[a + k]
            if u == source:
                has_src = True
            snap_u1[k] = u1[u]
            snap_p2[k] = 1.0 - prod_q2_live[u]
            snap_f[k] = bar_f[u]
            snap_a[k] = bar_a[u]
            if snap_a[k] > 1e-15:
                any_active = True

        if not any_active:
            continue

        for k1 in range(use_sz):
            j = seg_flat[a + k1]
            aj = snap_a[k1]
            if aj <= 1e-15:
                continue
            uj = snap_u1[k1]
            f_in_j = snap_p2[k1] + snap_f[k1]
            if f_in_j > 1.0:
                f_in_j = 1.0

            for k2 in range(use_sz):
                if k1 == k2:
                    continue
                l = seg_flat[a + k2]
                if l == source:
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

                if uj > 1e-15:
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
                            prod_q2_live[l] *= 1.0 - new_t
                            if seen[l] == 0:
                                seen[l] = 1
                                if n_touched < len(touched):
                                    touched[n_touched] = l
                                    n_touched += 1
                            break
                        h = (h + 1) & mask

        if has_src:
            for k in range(use_sz):
                u = seg_flat[a + k]
                if u != source:
                    u1[u] = 1.0 - (1.0 - u1[u]) * (1.0 - p)
                    if seen[u] == 0:
                        seen[u] = 1
                        if n_touched < len(touched):
                            touched[n_touched] = u
                            n_touched += 1

    prod_q2 = np.ones(n, np.float64)
    for idx in range(n_used):
        slot = used_keys[idx]
        l = keys[slot] % n
        t_jl = vals[slot]
        if t_jl > 1.0:
            t_jl = 1.0
        prod_q2[l] *= 1.0 - t_jl

    n2_exact = 1.0
    n_ub_tight = 1.0
    n_ub_f = 1.0
    n_ub_a = 1.0

    if n_touched < len(touched):
        for idx in range(n_touched):
            l = touched[idx]
            p2 = 1.0 - (1.0 - u1[l]) * prod_q2[l]
            ub_f = min(1.0, p2 + bar_f[l])
            ub_a = min(1.0, bar_a[l])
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
            p2 = 1.0 - (1.0 - u1[l]) * prod_q2[l]
            ub_f = min(1.0, p2 + bar_f[l])
            ub_a = min(1.0, bar_a[l])
            ub = ub_f if ub_f < ub_a else ub_a
            if ub < p2:
                ub = p2
            n2_exact += p2
            n_ub_tight += ub
            n_ub_f += ub_f
            n_ub_a += ub_a

    return n2_exact, n_ub_tight, n_ub_f, n_ub_a


@njit(cache=True)
def temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    """Event-driven Temporal Dynamic Message Passing (Koher et al., PRX 2019) for SI spreading."""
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

    old_surv = np.empty(64, np.float64)

    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a = seg_ptr[e]
        b = seg_ptr[e + 1]
        sz = b - a
        if sz < 2:
            continue
        use_sz = sz if sz <= 64 else 64
        any_inf = False
        for k in range(use_sz):
            u = seg_flat[a + k]
            su = surv[u]
            old_surv[k] = su
            if su < 1.0 - 1e-15:
                any_inf = True
        if not any_inf:
            continue

        for k1 in range(use_sz):
            j = seg_flat[a + k1]
            sj = old_surv[k1]
            if sj >= 1.0 - 1e-15:
                continue
            for k2 in range(use_sz):
                if k1 == k2:
                    continue
                l = seg_flat[a + k2]
                if l == source:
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

    reach = 1.0
    if n_touched < len(touched):
        for i in range(n_touched):
            sv = min(1.0, max(0.0, surv[touched[i]]))
            reach += 1.0 - sv
    else:
        for node in range(n):
            if node != source:
                sv = min(1.0, max(0.0, surv[node]))
                reach += 1.0 - sv
    return reach


@njit(cache=True)
def causal_two_step_sweep_legacy(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    """Legacy marginal-independence sweep approximation (included solely for ablation against exact_twohop_operator)."""
    u1 = np.zeros(n, np.float64)
    prod_miss2 = np.ones(n, np.float64)
    m_raw_g1 = 0.0
    g2_tree_raw = 0.0

    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a = seg_ptr[e]
        b = seg_ptr[e + 1]
        if b - a < 2:
            continue
        has_src = False
        for k in range(a, b):
            if seg_flat[k] == source:
                has_src = True
                break
        for k1 in range(a, b):
            j = seg_flat[k1]
            if j != source and u1[j] > 1e-12:
                uj = u1[j]
                for k2 in range(a, b):
                    l = seg_flat[k2]
                    if l != source and l != j:
                        g2_tree_raw += uj * p
                        prod_miss2[l] *= 1.0 - uj * p
        if has_src:
            for k in range(a, b):
                u = seg_flat[k]
                if u != source:
                    m_raw_g1 += p
                    u1[u] = 1.0 - (1.0 - u1[u]) * (1.0 - p)

    g1_sat = 0.0
    g2_net = 0.0
    for node in range(n):
        if node != source:
            g1_sat += u1[node]
            g2_net += (1.0 - u1[node]) * (1.0 - prod_miss2[node])
    return m_raw_g1, g1_sat, g2_tree_raw, g2_net


def finite_n_closure(g1: float, g2_net: float, n: int, r2_cap: float | None = 4.0) -> float:
    """Finite-size Poisson-branching continuation ``N_master(D)``.

    ``r2_cap=0.0`` returns the exact two-hop reach ``1 + g1 + g2_net`` without continuation.
    ``r2_cap=4.0`` is the manuscript default cap; ``r2_cap=None`` removes the cap.
    """
    denom = max(float(n - 1), 1.0)
    if r2_cap == 0.0:
        return 1.0 + g1 + g2_net
    r2_raw = g2_net / max(g1, 1e-6)
    r2 = r2_raw if r2_cap is None else min(r2_raw, r2_cap)
    tree = g1 + g2_net * (1.0 + r2)
    return 1.0 + denom * (1.0 - math.exp(-min(tree / denom, 50.0)))


def n_master_exact_g3(g1: float, g2_net: float, g3_tree: float, n: int) -> float:
    """Cap-free closure adding the third-generation tree bound ``g3_tree``."""
    denom = max(float(n - 1), 1.0)
    tree = g1 + g2_net + min(g3_tree, denom * 10.0)
    return 1.0 + denom * (1.0 - math.exp(-min(tree / denom, 50.0)))


@njit(cache=True)
def contagion_simple(time, ptr, flat, n, p, deadline, source, seed):
    """Single-hit (r=1, concave ``Psi_1(c) = 1 - (1-p)^c``) Monte Carlo SI cascade."""
    np.random.seed(seed)
    state = np.zeros(n, np.bool_)
    state[source] = True
    count = 1
    for e in range(len(time)):
        if time[e] > deadline:
            break
        pressure = 0
        for k in range(ptr[e], ptr[e + 1]):
            if state[flat[k]]:
                pressure += 1
        if pressure > 0:
            prob = 1.0 - (1.0 - p) ** pressure
            for k in range(ptr[e], ptr[e + 1]):
                node = flat[k]
                if not state[node] and np.random.random() < prob:
                    state[node] = True
                    count += 1
    return count


@njit(cache=True)
def cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, r_thresh, deadline, seed_nodes, rng_seed):
    """Cumulative r-hit contagion allowing repeated hits from the same active partner."""
    np.random.seed(rng_seed)
    active = np.zeros(n, np.bool_)
    hits = np.zeros(n, np.int32)
    count = 0
    for i in range(len(seed_nodes)):
        u = seed_nodes[i]
        if not active[u]:
            active[u] = True
            count += 1
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        n_act = 0
        for k in range(a, b):
            if active[seg_flat[k]]:
                n_act += 1
        if n_act == 0:
            continue
        for k in range(a, b):
            u = seg_flat[k]
            if not active[u]:
                for _ in range(n_act):
                    if np.random.random() < p:
                        hits[u] += 1
                        if hits[u] >= r_thresh:
                            active[u] = True
                            count += 1
                            break
    return count


@njit(cache=True)
def cascade_distinct_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, r_thresh, deadline, seed_nodes, rng_seed):
    """Complex contagion requiring ``r_thresh`` distinct active partners (Centola & Macy 2007)."""
    np.random.seed(rng_seed)
    active = np.zeros(n, np.bool_)
    dist_hits = np.zeros(n, np.int32)
    endorsers = np.full((n, 4), -1, np.int32)
    count = 0
    for i in range(len(seed_nodes)):
        u = seed_nodes[i]
        if not active[u]:
            active[u] = True
            count += 1
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_act = False
        for k in range(a, b):
            if active[seg_flat[k]]:
                has_act = True
                break
        if not has_act:
            continue
        newly = np.empty(b - a, np.int64)
        n_new = 0
        for k_u in range(a, b):
            u = seg_flat[k_u]
            if active[u]:
                continue
            for k_j in range(a, b):
                j = seg_flat[k_j]
                if not active[j] or j == u:
                    continue
                already = False
                dh = dist_hits[u]
                for slot in range(dh):
                    if endorsers[u, slot] == j:
                        already = True
                        break
                if already:
                    continue
                if np.random.random() < p:
                    if dh < 4:
                        endorsers[u, dh] = j
                    dist_hits[u] = dh + 1
                    if dist_hits[u] >= r_thresh:
                        newly[n_new] = u
                        n_new += 1
                        break
        for i in range(n_new):
            u = newly[i]
            if not active[u]:
                active[u] = True
                count += 1
    return count


@njit(cache=True)
def coincidence_cascade(seg_t, seg_ptr, seg_flat, n, tau_c, deadline, source):
    """Deterministic leaky two-hit coincidence cascade within coincidence window ``tau_c``."""
    active = np.zeros(n, np.bool_)
    active[source] = True
    last_hit = np.full(n, -1e18, np.float64)
    count = 1
    for e in range(len(seg_t)):
        t = seg_t[e]
        if t > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_act = False
        for k in range(a, b):
            if active[seg_flat[k]]:
                has_act = True
                break
        if has_act:
            for k in range(a, b):
                u = seg_flat[k]
                if not active[u]:
                    if t - last_hit[u] <= tau_c:
                        active[u] = True
                        count += 1
                    else:
                        last_hit[u] = t
    return count
