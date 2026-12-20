"""T7. Cost-aware conventional decisions, minimax fallback and observation requirements."""

import numpy as np
import pandas as pd
from settings import OUT, DATA, stream
from candidate_interventions import ACTIONS
from robust_mixture import solve

TOL = 0.005
COSTS = [0.0, 0.005, 0.02]
MENUS = {"open": list(range(9)), "strict": [0, 6], "binned": [0, 7]}


def pairwise(Y):
    """Entry (i,j) is worst regret of i relative to j."""
    return (Y[None, :, :] - Y[:, None, :]).max(axis=2)


def certificates(cross, edited, conventional):
    for cost in COSTS:
        fee = cost * edited
        loss = cross + fee[:, None] - fee[None, :]
        worst = loss.max(1)
        v = worst.min()
        yield dict(
            cost=cost,
            ordinary=worst[conventional],
            pure=v,
            rule=int(worst.argmin()),
            stage=(
                "sufficient"
                if worst[conventional] <= TOL + 1e-10
                else "change_rule"
                if v <= TOL + 1e-10
                else "identify"
            ),
        )


def common():
    env = pd.read_parquet(OUT / "envelopes.parquet").query("id<354")
    q = pd.read_csv(OUT / "intervention_constraints.csv").query("id<354")
    moved = (
        q.pivot(index=["id", "d", "budget"], columns="action", values="changed_slots")[
            ACTIONS
        ]
        > 0
    )
    rows = []
    for r in env.itertuples():
        k = r.ranks
        Y = 1 - np.stack(r.loss)
        ed = moved.loc[r.id, r.d, r.budget].to_numpy()
        for ceiling in [2, 4, 0]:
            panel = (
                Y
                if not ceiling
                else np.stack([np.interp(np.arange(1, ceiling + 1), k, y) for y in Y])
            )
            pair = pairwise(panel)
            for menu, ids in MENUS.items():
                conv = 3 if menu == "open" else 0
                for info in certificates(pair[np.ix_(ids, ids)], ed[ids], conv):
                    mixed = np.nan
                    if (
                        r.d == 10
                        and r.budget == 0.20
                        and ceiling == 0
                        and info["cost"] == 0
                    ):
                        mixed = solve(panel[ids])[1]
                    rows.append(
                        dict(
                            id=r.id,
                            d=r.d,
                            budget=r.budget,
                            ceiling=ceiling,
                            menu=menu,
                            different=bool((np.ptp(panel[ids], axis=0) > 1e-12).any()),
                            mixed=mixed,
                            **info,
                        )
                    )
    f = pd.DataFrame(rows)
    f.to_parquet(DATA / "phase_diagram.parquet", index=False, compression="zstd")
    src = pd.read_csv(OUT / "sources.csv")[["id", "family"]]
    group = ["d", "budget", "ceiling", "cost", "menu"]
    x = f.merge(src)
    x = x.assign(
        sufficient=x.stage == "sufficient",
        identify=x.stage == "identify",
        change=x.stage == "change_rule",
    )
    m = ["sufficient", "identify", "change", "ordinary", "pure"]
    fx = (
        x.groupby(group + ["family"])[m]
        .mean()
        .groupby(group)
        .mean()
        .add_prefix("family_")
    )
    by = x.groupby(group).agg(
        n=("id", "size"),
        families=("family", "nunique"),
        different=("different", "sum"),
        sufficient=("sufficient", "sum"),
        change=("change", "sum"),
        identify=("identify", "sum"),
        p95=("pure", lambda y: y.quantile(0.95)),
    )
    by.join(fx).reset_index().to_csv(DATA / "phase_summary.csv", index=False)


def sample_bound(Y, n, k, delta=0.05, width=2.0):
    # Simultaneous all-action bound on pairwise yield differences.
    A = Y.shape[-2]
    return width * np.sqrt(np.log(A * (A - 1) * k / delta) / (2 * n))


def windows_panel(frame):
    panels = frame.groupby("window", sort=True)
    counts = np.unique(np.concatenate(frame.ranks.to_list() + [np.array([1])]))
    out = []
    for _, part in panels:
        assert part.action.to_list() == ACTIONS
        out.append(
            [
                np.minimum.outer(counts, r.ranks) @ r.ties / r.volume
                for r in part.itertuples()
            ]
        )
    return counts, np.stack(out)


def observation():
    x = pd.read_parquet(OUT / "candidate_spectra.parquet").query(
        "id>=3 and id<354 and d==10 and budget==.20"
    )
    source = pd.read_csv(OUT / "sources.csv").set_index("id")
    actual = []
    sim = []
    for i, g in x.groupby("id"):
        K, Y = windows_panel(g)
        if len(Y) < 3:
            continue
        for menu, ids in MENUS.items():
            Z = Y[:, ids]
            meta = dict(id=i, family=source.loc[i, "family"], menu=menu)
            test = pairwise(Z[-1]).max(1)
            for n in range(1, len(Y)):
                est = pairwise(Z[:n].mean(0)).max(1)
                pick = est.argmin()
                # Kmax is an a priori bound from a 200,000 projected-edge cap per window.
                rad = sample_bound(Z, n, 200000)
                actual.append(
                    dict(
                        meta,
                        n=n,
                        available=len(Y) - 1,
                        in_sample=est[pick],
                        observed=test[pick],
                        conventional=test[3 if menu == "open" else 0],
                        naive=est[pick] <= TOL + 1e-10,
                        false_reassurance=est[pick] <= TOL + 1e-10
                        and test[pick] > TOL + 1e-10,
                        radius=rad,
                        certified=est[pick] + rad <= TOL,
                    )
                )
            if menu != "open":
                continue
            # Conditional iid experiment. Draw entire windows. Target is expected per-window
            # yield, never the ratio of expected exposure counts used for the offline game.
            true = pairwise(Z.mean(0)).max(1)
            U = Z[:, None, :, :] - Z[:, :, None, :]
            width = np.ptp(U, axis=0)
            for n in [
                1,
                4,
                16,
                64,
                256,
                1024,
                4096,
                16384,
                65536,
                262144,
                1048576,
                4194304,
            ]:
                p = (
                    stream("burden", i, n).multinomial(
                        n, np.full(len(Z), 1 / len(Z)), size=64
                    )
                    / n
                )
                est = (p @ Z.reshape(len(Z), -1)).reshape(-1, len(ids), len(K))
                r = (est.max(1, keepdims=True) - est).max(2)
                choose = r.argmin(1)
                minloss = r.min(1)
                # Conditional support-aware width is known only in the simulated population.
                tight = sample_bound(Z, n, len(K), width=width)
                robust = np.zeros_like(r)
                for j in range(len(ids)):
                    robust[:, j] = (est - est[:, j : j + 1] + tight[j]).max(axis=(1, 2))
                sim.append(
                    dict(
                        meta,
                        n=n,
                        tolerance=TOL,
                        exact=true.min(),
                        ordinary=true[3],
                        possible=true.min() <= TOL + 1e-10,
                        observed_ok=np.mean(true[choose] <= TOL + 1e-10),
                        naive=(minloss <= TOL + 1e-10).mean(),
                        valid=(minloss + sample_bound(Z, n, 200000) <= TOL).mean(),
                        known_support=(robust.min(1) <= TOL + 1e-10).mean(),
                        ordinary_known=(robust[:, 3] <= TOL + 1e-10).mean(),
                    )
                )
    pd.DataFrame(actual).to_csv(DATA / "early_windows.csv", index=False)
    pd.DataFrame(sim).to_csv(DATA / "observation_burden.csv", index=False)


if __name__ == "__main__":
    common()
    observation()
