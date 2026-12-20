import argparse
from concurrent.futures import ProcessPoolExecutor

import networkx as nx

from candidate_interventions import (
    ACTIONS,
    Counter,
    counts_by_probe,
    proposals,
    windows,
)
from causal_certification import bounds, bracket
from common_rc import OUT, block, np, pd, save, seed, stream
from selective_control import frontier
from simulation.collective_cascades import MODELS, mc, unpack


def human_rules(w):
    # Baseline communities are estimated on this supplied schedule, not institutional labels.
    n = len(w.members)
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(zip(w.u, w.v))
    groups = list(nx.community.asyn_lpa_communities(g, seed=seed(*w.key, "groups")))
    cls = np.empty(n, int)
    for j, s in enumerate(groups):
        cls[list(s)] = j
    # Bubbles of size at most eight anchored by degree, filled with neighbours first.
    bubbles = np.full(n, -1)
    c = 0
    for k in sorted(g, key=g.degree, reverse=True):
        if bubbles[k] >= 0:
            continue
        ties = [l for l in g[k] if bubbles[l] < 0][:7]
        bubbles[[k] + ties] = c
        c += 1
    for name in ["paired_random", "bubbles", "community", "paired_gain"]:
        rng = stream(*w.key, "paired")
        t, u, v = w.t, w.u.copy(), w.v.copy()
        flip = rng.random(len(t)) < 0.5
        u[flip], v[flip] = v[flip], u[flip].copy()
        key = lambda a, b: tuple(sorted((int(a), int(b))))
        counts = Counter(map(key, u, v))
        supported = set(counts)
        used = Counter((time, key(a, b)) for time, a, b in zip(t, u, v))
        bins = np.clip((8 * t / w.span).astype(int), 0, 7)
        changes = 0
        limit = int(0.20 * len(t))
        for b in rng.permutation(8):
            seq = rng.permutation(np.where(bins == b)[0])
            for i, j in zip(seq[::2], seq[1::2]):
                if changes + 2 > limit:
                    break
                a, x, h, y = u[i], v[i], u[j], v[j]
                if len({a, x, h, y}) < 4:
                    continue
                old = [key(a, x), key(h, y)]
                new = [key(a, y), key(h, x)]
                if any(ab not in supported for ab in new):
                    continue
                if used[t[i], new[0]] or used[t[j], new[1]]:
                    continue
                if name == "bubbles" and sum(
                    bubbles[k] == bubbles[l] for k, l in new
                ) <= sum(bubbles[k] == bubbles[l] for k, l in old):
                    continue
                if name == "community" and (cls[x] != cls[y] or cls[a] != cls[h]):
                    continue
                if name == "paired_gain":
                    delta = lambda c: (c - 1) * 2.0 ** (-c - 1)
                    if sum(delta(counts[k]) for k in new) <= sum(
                        delta(counts[k] - 1) for k in old
                    ):
                        continue
                for k in old:
                    counts[k] -= 1
                for k in new:
                    counts[k] += 1
                used[t[i], new[0]] += 1
                used[t[j], new[1]] += 1
                v[i], v[j] = y, x
                changes += 2
        assert np.array_equal(np.bincount(np.r_[u, v]), np.bincount(np.r_[w.u, w.v]))
        yield name, t, u, v, changes, len(t)


def run_one(key):
    i, d, human = key
    w = windows(block(i), i, d)[0][-1]
    n = len(w.members)
    schedules = list(proposals(w, 0.20))
    if human:
        schedules.extend(human_rules(w))
    reps = 128 if human else 64
    if n < 2:
        return []
    m = min(n - 1, 4) if n > 1 else 1
    s = np.tile(w.probes, reps + 32)
    rng = stream(*w.key, "independent")
    seeds = np.array(
        [[k, *rng.choice(np.delete(np.arange(n), k), m - 1, replace=False)] for k in s],
        dtype=np.int64,
    )
    draws = rng.random((len(s), len(w.t)), dtype=np.float32)
    rows = []
    for p in [0.02, 0.05, 0.1, 0.2, 0.5, 0.7, -1.0]:
        native = None
        raw = []
        for name, ht, hu, hv, edited, total in schedules:
            if edited == 0 and native is not None:
                raw.append((dict(raw[0][0], action=name, opportunities=total), native))
                continue
            order = np.argsort(ht, kind="stable")
            t, u, v = ht[order].copy(), hu[order].copy(), hv[order].copy()
            edge = unpack(u, v, n)
            # Sensitivity with known synthetically heterogeneous probabilities in [0.1,0.5].
            prob = (
                np.full(len(t), p)
                if p > 0
                else 0.1
                + 0.4 * ((np.minimum(u, v) * 17 + np.maximum(u, v) * 13) % 11) / 10
            )
            lo, hi, dp = bounds(t, u, v, n, w.span, w.probes, prob)
            y = mc(
                t, u, v, edge, n, seeds, draws, order, prob, w.span, human or p == 0.5
            )
            train = y[:192, 0].mean()
            test = y[192:]
            if native is None:
                native = test
            counts = np.concatenate(counts_by_probe(u, v, w.probes))
            if p > 0:
                q = 1 - p
                first = (1 - q**counts).sum() / 6
                second = first - (counts * p * q ** (counts - 1)).sum() / 6
            else:
                first = second = np.nan
            row = dict(
                id=i,
                d=d,
                p=p,
                n=n,
                events=len(t),
                action=name,
                edits=edited,
                opportunities=total,
                sources=6,
                multi_seeds=m,
                reps=reps,
                local1=first,
                local2=second,
                lo=lo,
                hi=hi,
                dmp=dp,
                mc_train=train,
            )
            for j, model in enumerate(MODELS):
                row[model] = (
                    test[:, j].mean()
                    if human or p == 0.5 or j not in (3, 4, 6, 7, 9)
                    else np.nan
                )
            delta = (test[:, [1, 0]] - native[:, [1, 0]]) * [1.0, -1.0] / n
            for j, k in enumerate(["benefit", "suppression"]):
                row[k] = delta[:, j].mean()
                row[k + "_se"] = delta[:, j].reshape(-1, 6).mean(1).std(
                    ddof=1
                ) / np.sqrt(reps)
            raw.append((row, test))
        sub = pd.DataFrame([x for x, y in raw])
        for suffix, mask in [
            ("probe", sub.action.isin(ACTIONS)),
            (
                "people",
                sub.action.isin(
                    ["native", "paired_random", "bubbles", "community", "paired_gain"]
                ),
            ),
        ]:
            if suffix == "people" and not human:
                continue
            group = sub.loc[mask].copy()
            group["menu"] = suffix
            group["lower"], group["upper"] = bracket(group.lo.values, group.hi.values)
            group["pareto"] = frontier(group.benefit.values, group.suppression.values)
            group["local_margin"] = np.minimum(
                group.local2 - group.local2.iloc[0], group.local1.iloc[0] - group.local1
            )
            rows += group.to_dict("records")
    return rows


def run(workers):
    f = pd.read_parquet(OUT / "candidate_spectra.parquet")
    x = (
        f[(f.d.isin([10, 20])) & (f.action == "native") & (f.budget == 0.2)]
        .groupby(["id", "d"])
        .tail(1)
    )
    screen = (
        pd.read_csv(OUT / "eligibility.csv")
        .query("d in (10,20)")
        .merge(pd.read_csv(OUT / "sources.csv"))
        .merge(x[["id", "d", "pairs"]], how="left")
        .sort_values("id")
    )
    ids = []
    reasons = []
    seen = set()
    for r in screen.itertuples():
        k = r.family, r.d
        human = pd.notna(r.human)
        if not r.n:
            reason = "no_window"
        elif not human and r.pairs > 2000:
            reason = "size"
        elif not human and k in seen:
            reason = "family"
        else:
            reason = "included"
            seen.add(k)
            ids.append((r.id, r.d, human))
        reasons.append(reason)
    screen["cascade"] = reasons
    save(screen[["id", "d", "pairs", "cascade"]], "cascade_screen.csv")
    out = []
    with ProcessPoolExecutor(workers) as pool:
        for k, r in zip(ids, pool.map(run_one, ids)):
            out += r
            print(k, len(out), flush=True)
    save(out, "cascade_results.parquet")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=5)
    run(parser.parse_args().workers)
