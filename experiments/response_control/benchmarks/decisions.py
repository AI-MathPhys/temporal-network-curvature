"""E1 and E2, fixed menu evaluation. Windows are the resampling unit."""

import time

from sklearn.model_selection import GroupKFold

from candidate_interventions import ACTIONS, splits
from common_rc import OUT, np, pd, save, stream
from rank_regret import capacities, nondominated, regret
from robust_mixture import solve
from selective_control import frontier, mix_margin, selective
from simulation.local_response import DNAMES, NAMES


def decisions(Y, features, K, s):
    # Features and yields are measured only on the supplied block.
    R = regret(Y)
    vals = R.max(1)
    k2 = (
        Y[:, K.searchsorted(2, side="right") - 1]
        if 2 in K
        else np.array([np.interp(2, K, y) for y in Y])
    )
    grid = np.column_stack(
        [
            s[:, :6] / np.array([0.02, 0.05, 0.1, 0.2, 0.5, 0.7]),
            s[:, 30:34] / [1 - np.exp(-0.25), 1 - np.exp(-0.04), 0.25, 1 / 21],
            Y[:, 0],
            k2,
        ]
    )
    rules = dict(
        native=0,
        min_burst=np.argmin(features[:, 0]),
        entropy=np.argmax(features[:, 1]),
        balance=np.argmin(features[:, 2]),
        diversity=np.argmax(features[:, 3]),
        recurrence=np.argmax(features[:, 4]),
        single=np.argmax(s[:, 4]),
        cap2=np.argmax(k2),
        scenario=np.argmin(regret(grid).max(1)),
        pure=np.argmin(vals),
    )
    weights = {m: np.eye(len(Y))[a] for m, a in rules.items()}
    w, v, lo = solve(Y)
    weights["mixed"] = w
    weights["random"] = np.full(len(Y), 1 / len(Y))
    return weights, R, regret(grid), v, lo


def bootstrap(hist, ix, Y, K, pure, rng):
    # Sample windows jointly for every rule, retaining every rank knot.
    np.array(ix)
    n = len(ix)
    if n < 2:
        return {}
    y = []
    mass = []
    for j in ix:
        h = hist[j]
        kk, yy = capacities(h)
        y.append(np.array([np.interp(K, kk, row) for row in yy]))
        mass.append(h[0] @ np.arange(len(h[0])))
    p = rng.multinomial(n, np.ones(n) / n, 400) * np.asarray(mass)
    err = (p / p.sum(1)[:, None]) @ np.reshape(y, (n, -1)) - Y.ravel()
    err = np.abs(err.reshape(400, *Y.shape)).max(2)
    eps = np.quantile(err.max(1), 0.95)
    # Joint max standardized by actionwise RMS. This is a bootstrap diagnostic only.
    scale = np.sqrt((err**2).mean(0)).clip(1e-12)
    e = scale * np.quantile((err / scale).max(1), 0.95)
    i = pure.argmax()
    upper = max(
        [0.0] + [max(r - Y[i]) + e[j] + e[i] for j, r in enumerate(Y) if i != j]
    )
    return dict(eps=eps, robust_upper=upper, eps_action=e[i], cert005=upper <= 0.005)


def run():
    a = pd.read_parquet(OUT / "candidate_spectra.parquet")
    f = pd.read_parquet(OUT / "local_response_results.parquet")
    assert a[["id", "d", "budget", "window", "action"]].equals(
        f[["id", "d", "budget", "window", "action"]]
    )
    features = f[["burst", "entropy", "variance", "diversity", "recurrence"]].to_numpy()
    score = f[NAMES + DNAMES].to_numpy()
    names_arr = a.action.to_numpy()
    sparse = list(zip(a.ranks, a.ties))
    edits = a.edits.to_numpy()
    regs = []
    sels = []
    tests = []
    policies = []
    unc = []
    curves = []
    for count, ((i, d, b), indices) in enumerate(
        a.groupby(["id", "d", "budget"], sort=False).indices.items()
    ):
        if count % 500 == 0:
            print(count, flush=True)
        ix = indices.reshape(-1, len(ACTIONS))
        assert (names_arr[ix] == ACTIONS).all()
        m = max(int(sparse[j][0][-1]) for j in indices) + 1
        hist = np.zeros((*ix.shape, m), dtype="int64")
        for j, h in zip(indices, hist.reshape(-1, m)):
            c, t = sparse[j]
            h[c] = t
        primary = d == 10 and b == 0.2
        for menu, keep in [
            ("open", list(range(9))),
            ("strict", [0, 6]),
            ("binned", [0, 7]),
        ]:
            names = [ACTIONS[j] for j in keep]
            rows = ix[:, keep]
            hh = hist[:, keep]
            key = dict(id=i, d=d, budget=b, menu=menu)
            for part, J in splits(len(rows)):
                if menu != "open" and part != "all" and not primary:
                    continue
                meta = dict(key, part=part)
                tic = time.perf_counter()
                H = hh[J].sum(0)
                K, Y = capacities(H)
                mass = H[0] @ np.arange(m)
                x = score[rows[J]].sum(0) / mass
                shares = features[rows[J]].mean(0)
                W, R, G, v, lo = decisions(Y, shares, K, x)
                elapsed = time.perf_counter() - tic
                pure = R.max(1).min()
                nd = nondominated(Y)
                regs.append(
                    dict(
                        meta,
                        windows=len(J),
                        mass=mass,
                        moved=int((edits[rows[J]].sum(0) > 0).sum()),
                        distinct=len(np.unique(Y, axis=0)),
                        dominant=pure < 1e-12,
                        front=int(nd.sum()),
                        unique_front=len(np.unique(Y[nd], axis=0)),
                        max_loss=R.max(),
                        pure=pure,
                        choice=names[W["pure"].argmax()],
                        mixed=v,
                        dual=lo,
                        mix="|".join(
                            f"{n}={q:.12g}"
                            for n, q in zip(names, W["mixed"])
                            if q > 1e-12
                        ),
                        native=R[0].max(),
                        gain_single=x[:, 4].max() - x[0, 4],
                        gain_repeat=x[:, 10].max() - x[0, 10],
                        linear_spread=np.ptp(x[:, 34]),
                        runtime_ms=1000 * elapsed,
                    )
                )
                M, Z = selective(x[:, 10], x[:, 4])
                best = M.argmax()
                worst = np.c_[x[:, 9:12] - x[0, 9:12], x[0, 3:6] - x[:, 3:6]]
                mw, mix = mix_margin(worst)
                sels.append(
                    dict(
                        meta,
                        choice=names[best],
                        margin=M[best],
                        gain=Z[best, 0],
                        suppression=Z[best, 1],
                        efficient="|".join(
                            n for n, yes in zip(names, frontier(*Z.T)) if yes
                        ),
                        robust=worst.min(1).max(),
                        robust_mix=mix,
                        distinct_margin=selective(x[:, 39], x[:, 4])[0].max(),
                    )
                )
                if part == "train":
                    frozen = {**W, "selective": np.eye(len(names))[best]}
                    trainY = Y
                    trainK = K
                    if primary:
                        unc.append(
                            dict(
                                key,
                                **bootstrap(
                                    hh, J, Y, K, W["pure"], stream(i, menu, "boot")
                                ),
                            )
                        )
                if part in ("test", "validation"):
                    for method, w in frozen.items():
                        r = w @ R
                        g = w @ G
                        tests.append(
                            dict(
                                meta,
                                method=method,
                                worst=r.max(),
                                mean=g.mean(),
                                plausible=g.max(),
                                wrong=float(w @ (G > 1e-11).mean(1)),
                                excess=r.max() - pure,
                                oracle_pure=pure,
                                oracle_mixed=v,
                                oracle_response=0.0,
                                gain=w @ Z[:, 0],
                                suppression=w @ Z[:, 1],
                                movable=len(np.unique(Y, axis=0)) > 1,
                            )
                        )
                    if primary and part == "test":
                        U = np.union1d(K, trainK)
                        e = np.array(
                            [
                                max(abs(np.interp(U, K, y) - np.interp(U, trainK, z)))
                                for y, z in zip(Y, trainY)
                            ]
                        )
                        assert (frozen["pure"] @ R).max() - pure <= 4 * max(e) + 1e-10
                        unc[-1].update(
                            realized_eps=max(e), test_regret=max(frozen["pure"] @ R)
                        )
                    if menu == "open" and primary:
                        for n, r in zip(names, R):
                            policies.append(dict(meta, action=n, worst=r.max()))
                if part == "all" and menu == "open":
                    curves.append(
                        dict(
                            key,
                            ranks=K,
                            loss=1 - Y,
                            weights=W["mixed"],
                            hit1=x[:, 4],
                            hit2=x[:, 10],
                        )
                    )
    save(regs, "robust_regret_results.csv")
    save(sels, "selective_control_results.csv")
    save(tests, "heldout.parquet")
    save(unc, "resampling.csv")
    for r in curves:
        r["loss"] = r["loss"].tolist()
    save(curves, "envelopes.parquet")
    cross_validate(pd.DataFrame(policies))


def cross_validate(df):
    src = pd.read_csv(OUT / "sources.csv")
    allsites = src[(src.role == "primary") & (src.id >= 3)].copy()
    allsites["fold"] = -1
    for j, (_, ix) in enumerate(GroupKFold(5).split(allsites, groups=allsites.family)):
        allsites.loc[allsites.index[ix], "fold"] = j
    x = df.merge(allsites, on="id")
    results = []
    for label in ["fold", "domain"]:
        for value, G in x.groupby(label):
            train = x[(~x.family.isin(G.family)) & (x.part == "validation")]
            scores = (
                train.groupby(["family", "action"])
                .worst.mean()
                .groupby("action")
                .mean()
            )
            test = G[G.part == "test"]
            if len(scores):
                sel = scores.idxmin()
                for r in test[test.action == sel].itertuples():
                    results.append(
                        dict(
                            id=r.id,
                            protocol=label,
                            level=str(value),
                            selected=sel,
                            training_families=train.family.nunique(),
                            worst=r.worst,
                        )
                    )
    save(results, "generalization.csv")


if __name__ == "__main__":
    run()
