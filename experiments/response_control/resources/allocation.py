"""All labelled allocations of two six-cue budgets. Simulator outcomes are separate."""

from itertools import product
import json, sys
import numpy as np
import pandas as pd
from settings import DATA, WORK, stream
from rank_regret import regret
from robust_mixture import solve

RULES = ["single", "three", "fine", "coarse"]
MENU = ["persistent", "rotating", "paired", "graded", "asymmetric"]


def allocations():
    vectors = ["".join(map(str, x)) for x in product(range(7), repeat=3) if sum(x) == 6]
    rows = []
    for a, b in product(vectors, repeat=2):
        counts = np.array(list(a + b), float)
        pair = tuple(
            sorted(("".join(sorted(k, reverse=True)) for k in (a, b)), reverse=True)
        )
        # fine and coarse are idealized reliability limits for an unbounded open plane.
        rows.append(
            dict(
                a=a,
                b=b,
                shape="-".join(pair),
                single=np.mean(1 - 0.2**counts),
                three=np.mean(counts >= 3),
                fine=np.mean(1 - np.exp(-counts * 0.28**2 / (2 * 0.12**2))),
                coarse=np.mean(1 - np.exp(-counts * 0.28**2 / (2 * 0.38**2))),
            )
        )
    x = pd.DataFrame(rows)
    x.to_csv(DATA / "robot_allocations.csv", index=False)
    results = []
    for axes in [RULES[:2], RULES[2:], RULES]:
        for menu in ["extremes", "expanded"]:
            f = x.drop_duplicates("shape")
            if menu == "extremes":
                f = f[f["shape"].isin(["600-600", "222-222"])]
            Y = f[axes].to_numpy()
            R = regret(Y).max(1)
            w, v, lo = solve(Y)
            results.append(
                dict(
                    models="|".join(axes),
                    menu=menu,
                    shapes=len(f),
                    pure=R.min(),
                    chosen=f.iloc[R.argmin()]["shape"],
                    mixed=v,
                    support="|".join(
                        f"{n}={p:.10f}" for n, p in zip(f["shape"], w) if p > 1e-9
                    ),
                )
            )
    y = pd.DataFrame(results)
    y.to_csv(DATA / "robot_games.csv", index=False)
    print(y.to_string(index=False))


def report(folder=None):
    if folder:
        x = pd.DataFrame(
            [json.loads(p.read_text()) for p in sorted(folder.glob("*.json"))]
        )
        assert len(x) == 280 and x.groupby(["seed", "regime", "arm"]).size().eq(1).all()
        x.to_csv(DATA / "navigation.csv", index=False)
    else:
        x = pd.read_csv(DATA / "navigation.csv")
    quality = x.groupby("seed").qc.all()
    rows = []
    transfer = []
    for selection, df in [
        ("all", x),
        ("passing", x[x.seed.isin(quality[quality].index)]),
    ]:
        for scenarios, regs in [
            ("original", RULES[:2]),
            ("localization", RULES[2:]),
            ("all", RULES),
        ]:

            def panel(split):
                y = df[df.split == split].pivot(
                    index="seed", columns=["arm", "regime"], values="arrived"
                )
                return y.reindex(
                    columns=pd.MultiIndex.from_product([MENU, regs])
                ).values.reshape(len(y), len(MENU), len(regs))

            a = panel("calibration")
            b = panel("holdout")
            if not len(a) or not len(b):
                continue
            Y = a.mean(0)
            Z = b.mean(0)
            for menu in [2, 5]:
                R = regret(Y[:menu]).max(1)
                fixed = np.eye(menu)[R.argmin()]
                mix = solve(Y[:menu])[0]
                for method, v in [("fixed", fixed), ("mixed", mix)]:
                    idx = stream("robot-stability").integers(
                        len(b), size=(4000, len(b))
                    )
                    y = b[idx].mean(1)
                    loss = y.max(1) - v @ y[:, :menu]
                    lo, hi = np.quantile(loss.max(1), [0.025, 0.975])
                    transfer.append(
                        dict(
                            selection=selection,
                            scenarios=scenarios,
                            menu=menu,
                            method=method,
                            chosen="|".join(
                                f"{k}={w:.6g}" for k, w in zip(MENU, v) if w > 0
                            ),
                            trained=R.min()
                            if method == "fixed"
                            else solve(Y[:menu])[1],
                            regret=(Z.max(0) - v @ Z[:menu]).max(),
                            low=lo,
                            high=hi,
                            seeds=len(b),
                            mean=(v @ Z[:menu]).mean(),
                        )
                    )
            if scenarios != "all":
                continue
            for j, arm in enumerate(MENU):
                rows.append(
                    dict(
                        selection=selection,
                        arm=arm,
                        seeds=len(b),
                        **dict(zip(regs, Z[j])),
                        regret=regret(Z).max(1)[j],
                    )
                )
    pd.DataFrame(rows).to_csv(DATA / "navigation_means.csv", index=False)
    pd.DataFrame(transfer).to_csv(DATA / "navigation_transfer.csv", index=False)


if __name__ == "__main__":
    allocations()
    if "collect" in sys.argv:
        report(WORK / "robot")
    elif (DATA / "navigation.csv").exists():
        report()
