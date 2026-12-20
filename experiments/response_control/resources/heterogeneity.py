"""Private-input stage. Never export node identifiers, contacts or group assignments."""

import numpy as np
import pandas as pd
import networkx as nx
from settings import DATA, OUT, seed
from common_rc import block
from candidate_interventions import windows, proposals, ACTIONS
from certificates import MENUS, pairwise, certificates


def local_scores(matrix):
    knots = np.unique(np.concatenate([*matrix, [1]]))
    return np.stack([np.minimum.outer(knots, row).sum(1) for row in matrix])


def scores(sets):
    return np.stack([local_scores(r) for r in sets])


def profile(ws, allowed=None):
    people = {}
    changed = np.zeros(len(ACTIONS), int)
    np.zeros(len(ACTIONS), int)
    total = 0
    for w in ws:
        actions = list(proposals(w, 0.20))
        for j, (name, t, u, v, edits, _) in enumerate(actions):
            assert name == ACTIONS[j]
            if (
                allowed is not None
                and edits
                and name in ["random", "diverse", "repeat", "guided"]
            ):
                v = v.copy()
                for k in np.where(v != w.v)[0]:
                    if not allowed(int(w.members[u[k]]), int(w.members[v[k]])):
                        v[k] = w.v[k]
                edits = int((v != w.v).sum())
            changed[j] += edits
            for k in w.probes:
                person = int(w.members[k])
                if person not in people:
                    people[person] = [[] for _ in ACTIONS]
                c = np.unique(np.r_[v[u == k], u[v == k]], return_counts=True)[1]
                people[person][j].extend(c)
                if j == 0:
                    total += c.sum()
    matrices = []
    x = []
    for samples in people.values():
        assert len(set(sum(s) for s in samples)) == 1
        matrices.append(local_scores(samples))
    # Concatenate per-source histograms into a common class for the shared kernel.
    for j in range(len(ACTIONS)):
        x.append([c for s in people.values() for c in s[j]])
    shared = pairwise(local_scores(x) / total)
    separate = sum(pairwise(y) for y in matrices) / total
    assert np.all(separate >= shared - 1e-10)
    return shared, separate, changed, len(people)


def filters(ws):
    G = nx.Graph()
    for w in ws[:-1]:
        G.add_edges_from(zip(w.members[w.u], w.members[w.v]))
    label = {}
    for j, group in enumerate(
        nx.community.asyn_lpa_communities(G, seed=seed(ws[0].key[0], "community"))
    ):
        for k in group:
            label[k] = j
    return {
        "observed": G.has_edge,
        "two_step": lambda u, v: (
            u in G and v in G and (G.has_edge(u, v) or not set(G[u]).isdisjoint(G[v]))
        ),
        "group": lambda u, v: u in label and v in label and label[u] == label[v],
        "roster": lambda u, v: True,
    }


def run():
    reference = (
        pd.read_csv(OUT / "robust_regret_results.csv")
        .query('d==10 and budget==.2 and part=="all" and menu=="open"')
        .set_index("id")
    )
    source = pd.read_csv(OUT / "sources.csv")
    rows = []
    social = []
    for row in source.itertuples():
        i = row.id
        if i not in reference.index:
            continue
        data = block(i)
        ws = windows(data, i, 10)[0]
        if i < 354:
            paired, sep, edits, persons = profile(ws)
            assert abs(paired.max(1).min() - reference.loc[i, "pure"]) < 1e-9
            for key, arr in [("shared", paired), ("source", sep)]:
                for menu, ids in MENUS.items():
                    loss = arr[np.ix_(ids, ids)]
                    for info in certificates(
                        loss, edits[ids] > 0, 3 if menu == "open" else 0
                    ):
                        rows.append(
                            dict(id=i, scope=key, people=persons, menu=menu, **info)
                        )
        if pd.notna(row.human) and len(ws) > 1:
            for key, allow in filters(ws).items():
                shared, separate, edits, n = profile(ws[-1:], allow)
                # Only the retargeting alternatives are comparable across these masks.
                ids = [0, 1, 2, 3, 4]
                for scope, arr in [("shared", shared), ("source", separate)]:
                    for info in certificates(arr[np.ix_(ids, ids)], edits[ids] > 0, 3):
                        social.append(
                            dict(
                                id=i,
                                site=row.human,
                                mask=key,
                                scope=scope,
                                changed_rules=int((edits[ids] > 0).sum()),
                                edits=int(sum(edits[ids])),
                                **info,
                            )
                        )
        if i % 25 == 0:
            print(i, flush=True)
    pd.DataFrame(rows).to_csv(DATA / "heterogeneity.csv", index=False)
    pd.DataFrame(social).to_csv(DATA / "partner_masks.csv", index=False)


if __name__ == "__main__":
    run()
