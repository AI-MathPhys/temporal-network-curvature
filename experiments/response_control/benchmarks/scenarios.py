"""Reach regret against a different oracle per environment, including heterogeneity."""

from common_rc import OUT, pd, save
from rank_regret import regret
from causal_certification import uncertain


def run():
    data = pd.read_parquet(OUT / "cascade_results.parquet")
    rows = []
    for (i, menu), x in data.groupby(["id", "menu"]):
        for scope in ("grid", "heterogeneous"):
            g = x[x.p > 0] if scope == "grid" else x[x.p < 0]

            def matrix(label):
                return g.pivot(
                    index="action", columns=["d", "p"], values=label
                ).sort_index()

            n = matrix("n")
            lo, hi = (matrix(k).values / n.values for k in ["lo", "hi"])
            lower, upper = uncertain(lo, hi)
            oracle = regret(matrix("si").values / n.values).max(1)
            loss = dict(
                twohop=regret(lo).max(1),
                midpoint=regret((lo + hi) / 2).max(1),
                bound=upper,
                dmp=regret(matrix("dmp").values / n.values).max(1),
                train=regret(matrix("mc_train").values / n.values).max(1),
            )
            if scope == "grid":
                loss["local"] = regret(matrix("local1").values / n.values).max(1)
            for method, values in loss.items():
                # Preserve native first on ties, then lexicographic order.
                j = n.index.get_loc("native")
                if values[j] > values.min() + 1e-12:
                    j = values.argmin()
                rows.append(
                    dict(
                        id=i,
                        menu=menu,
                        scope=scope,
                        scenarios=n.shape[1],
                        method=method,
                        action=n.index[j],
                        worst_observed=oracle[j],
                        lower=lower[j],
                        upper=upper[j],
                        oracle_pure=oracle.min(),
                        certified=upper[j] <= 1e-9,
                    )
                )
    save(rows, "reach_scenarios.csv")


if __name__ == "__main__":
    run()
