"""Sensitivity of the pooled capacity target to block variability and estimation."""

from benchmarks.evaluation import interval
from capacity_optimization import allocate, pooled
from common_rc import OUT, np, pd, save, stream


def run():
    f = pd.read_parquet(OUT / "receiver_marginals.parquet")
    s = pd.read_csv(OUT / "uncapped_arrivals.csv").query(
        'study=="shared_809" and primary'
    )
    rows = []
    effect = []
    for name, x in s.groupby("schedule"):
        sorted_x = x.sort_values("block")
        ids = sorted_x.run.tolist()
        assert len(ids) == 10
        mat = []
        for run in ids:
            M, rec = pooled(f[f.run == run])
            assert len(rec) == 32
            mat.append(M)
        n = max(z.shape[1] for z in mat)
        X = np.stack([np.pad(z, ((0, 0), (0, n - z.shape[1]))) for z in mat])
        rng = stream("shared")
        boots = rng.integers(0, len(X), (4000, len(X)))
        marg = X.sum(1).cumsum(1)
        sample = marg[boots].sum(1)
        Y = sample / sample[:, [-1]]
        for eta in [0.80, 0.90, 0.95, 0.99]:
            K, caps, _ = allocate(X.sum(0), eta)
            static = marg[:, K - 1] / marg[:, -1]
            stats = interval(static, "shared")
            hit = Y[:, K - 1] >= eta
            effect.append(
                dict(
                    schedule=name,
                    eta=eta,
                    K=K,
                    **stats,
                    met=int((static >= eta).sum()),
                    resampled_fraction=hit.mean(),
                    upper_K=int(
                        np.quantile((Y >= eta).argmax(1) + 1, 0.975, method="higher")
                    ),
                )
            )
            for j, Z in enumerate(X):
                k, c, _ = allocate(X.sum(0) - Z, eta)
                r = np.arange(len(Z))
                rows.append(
                    dict(
                        schedule=name,
                        target=eta,
                        block=sorted_x.iloc[j].block,
                        K=k,
                        slots=c.sum(),
                        equal=Z[:, :k].sum() / Z.sum(),
                        assigned=Z.cumsum(1)[r, c - 1].sum() / Z.sum(),
                    )
                )
    save(rows, "capacity_holdout.csv")
    save(effect, "capacity_stability.csv")
    # Joint choice and allocations selected strictly within the training runs.
    x = pd.DataFrame(rows).sort_values(["target", "block", "slots", "schedule"])
    save(x.groupby(["target", "block"], as_index=False).head(1), "joint_holdout.csv")


if __name__ == "__main__":
    run()
