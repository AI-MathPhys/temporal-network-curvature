"""Deterministic, conditional-on-window candidate construction."""

from common_rc import np, seed, stream
from feasibility_constraints import phase, switch


# Adapted from exp_atlas381_stage3_multiplicity to avoid importing graph plotting dependencies.
def _select_matched_windows(
    t_orig: np.ndarray,
    shuf_times: list[np.ndarray],
    deadline: float,
    n_win: int,
    seed: int,
    min_ev: int = 12,
) -> np.ndarray:
    n_ev = len(t_orig)
    t_end = float(t_orig[-1])
    if n_ev < min_ev or t_end - float(t_orig[0]) < deadline:
        return np.empty(0, dtype=np.float64)
    step = max(1, n_ev // 3000)
    cand_t0: list[float] = []
    for i in range(0, n_ev, step):
        t0 = float(t_orig[i])
        if t0 + deadline > t_end:
            break
        hi_o = int(np.searchsorted(t_orig, t0 + deadline, side="right"))
        if hi_o - i < min_ev:
            continue
        ok_all = True
        for ts in shuf_times:
            lo_s = int(np.searchsorted(ts, t0, side="left"))
            hi_s = int(np.searchsorted(ts, t0 + deadline, side="right"))
            if hi_s - lo_s < max(6, min_ev // 2):
                ok_all = False
                break
        if ok_all:
            cand_t0.append(t0)
    if len(cand_t0) < 4:
        return np.empty(0, dtype=np.float64)
    rng = np.random.default_rng(seed)
    idx = np.sort(
        rng.choice(len(cand_t0), size=min(n_win, len(cand_t0)), replace=False)
    )
    return np.asarray([cand_t0[j] for j in idx], dtype=np.float64)


from collections import Counter
from dataclasses import dataclass

ACTIONS = [
    "native",
    "random",
    "repeat",
    "diverse",
    "guided",
    "timing",
    "strict",
    "bin8",
    "phase",
]


@dataclass
class Window:
    t: np.ndarray
    u: np.ndarray
    v: np.ndarray
    probes: np.ndarray
    members: np.ndarray
    span: float
    start: float
    key: tuple


def windows(data, i, d):
    t, p, f, n, mu = data
    D = d * mu
    starts = _select_matched_windows(t, [], D, 64, seed(i, d, "windows"))
    ordered = []
    for a in starts:
        if not ordered or a > ordered[-1] + D:
            ordered.append(a)
    sample = np.linspace(0, len(ordered) - 1, min(6, len(ordered))).round().astype(int)
    excluded = Counter()
    if not ordered:
        excluded["no_qualified_start"] = 1
    good = []
    for num in sample:
        a = ordered[num]
        lo, hi = t.searchsorted(a), t.searchsorted(a + D, side="right")
        sizes = np.diff(p[lo : hi + 1]).astype(np.int64)
        if sizes @ (sizes - 1) > 400000:
            excluded["over_200000_projected_pairs"] += 1
            continue
        parts = []
        for s in np.unique(sizes):
            if s < 2:
                continue
            j = np.where(sizes == s)[0] + lo
            x, y = np.triu_indices(s, 1)
            nodes = f[p[j, None] + np.arange(s)]
            parts.append(
                (np.repeat(t[j] - a, len(x)), nodes[:, x].ravel(), nodes[:, y].ravel())
            )
        if not parts:
            excluded["no_pairs"] += 1
            continue
        tt, u, v = map(np.concatenate, zip(*parts))
        ix = tt.argsort(kind="stable")
        tt = tt[ix]
        u = u[ix]
        v = v[ix]
        keep = u != v
        tt, u, v = tt[keep], u[keep], v[keep]
        people, (u, v) = np.unique(np.stack([u, v]), return_inverse=True)
        early = tt <= min(mu, max(0.25 * D, 1e-9))
        active = np.union1d(u[early], v[early])
        key = (i, d, int(num))
        if not len(active):
            excluded["no_active_source"] += 1
            continue
        probes = stream(*key, "sources").choice(active, 6)
        focus = np.zeros(len(people), bool)
        focus[probes] = True
        reverse = focus[v] & ~focus[u]
        u[reverse], v[reverse] = v[reverse], u[reverse].copy()
        good.append(Window(tt, u, v, probes, people, D, a, key))
    return good, dict(excluded)


def proposals(w, b):
    """Yield action, times, endpoints, changed/eligible counts. No re-sorting here."""
    t, u, v = w.t, w.u, w.v
    focus = np.zeros(len(w.members), bool)
    focus[w.probes] = True
    ids = np.flatnonzero(focus[u] & ~focus[v])
    a, l, r = t[ids], u[ids], v[ids]
    pool = np.where(~focus)[0]
    L = int(b * len(ids))
    order = stream(*w.key, "slots").permutation(len(ids))
    take = order[:L]
    yield "native", t, u, v, 0, len(ids)
    for name in ACTIONS[1:]:
        rng = stream(*w.key, name)
        z = r.copy()
        h = a
        if L and len(pool) > 1:
            if name == "random":
                z[take] = rng.choice(pool, L)
            elif name in ("repeat", "diverse", "guided"):
                for k in np.unique(l[take]):
                    pick = take[l[take] == k]
                    counts = np.bincount(r[l == k], minlength=len(focus))
                    if name == "repeat":
                        z[pick] = counts.argmax()
                    elif name == "diverse":
                        chosen = rng.choice(pool, len(pick))
                        z[pick] = np.where(
                            counts[chosen] < counts[r[pick]], chosen, r[pick]
                        )
                    else:
                        # Improve P(X>=2)-P(X>=1) for X~Bin(c,1/2), updated after each edit.
                        top = np.argsort(-counts)[:4]
                        top = top[counts[top] > 0]
                        cand = np.r_[top, rng.choice(pool, 4)]

                        def delta(c):
                            return (c - 1) * np.exp2(-c - 1.0)

                        for j in pick:
                            old = r[j]
                            g = delta(counts[cand])
                            best = g.argmax()
                            new = cand[best]
                            if old != new and g[best] > delta(counts[old] - 1) + 1e-12:
                                z[j] = new
                                counts[old] -= 1
                                counts[new] += 1
            elif name == "timing":
                h = a.copy()
                h[take] = rng.permutation(a[take])
            elif name == "phase":
                h = phase(a, l, w.span, L)
            else:
                z = switch(a, l, r, order, L, rng, w.span, name == "strict")
        changed = int(np.count_nonzero((z != r) | (h != a)))
        assert changed <= L
        if changed:
            out = v.copy()
            out[ids] = z
            ht = t
            if h is not a:
                ht = t.copy()
                ht[ids] = h
            yield name, ht, u, out, changed, len(ids)
        else:
            yield name, t, u, v, 0, len(ids)


def counts_by_probe(u, v, s):
    return [np.unique(np.r_[v[u == k], u[v == k]], return_counts=True)[1] for k in s]


def splits(n):
    yield "all", list(range(n))
    if n >= 3:
        yield "train", list(range(n - 2))
        yield "validation", [n - 2]
        yield "test", [n - 1]
