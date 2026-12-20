from common_rc import OUT, np, pd, save, stream
from rank_regret import regret
from response_acquisition import ALL, WIDTH, Planner, Q, bank, observe


def run():
    env = pd.read_parquet(OUT / "envelopes.parquet")
    cases = []
    for r in env.query("id<354 and d==10 and budget==0.2").itertuples():
        # Exact compressed spectra -> counts of ties via second differences.
        k = r.ranks
        Y = 1 - np.stack(r.loss)
        slope = np.diff(np.c_[np.zeros(len(Y)), Y], axis=1) / np.diff(np.r_[0, k])
        weights = -np.diff(np.c_[slope, np.zeros(len(Y))], axis=1)
        y = weights @ bank(k).T
        assert np.allclose(y[:, -1], 1.0)
        V = regret(y).max(1).min()
        cases.append((r.id, y, np.maximum(weights[0], 0.0), k, V))
    save([dict(id=i, initial=v) for i, y, f, k, v in cases], "measurement_screen.csv")
    # Include every ambiguous case and a systematic sample of resolved cases.
    cases = [r for r in cases if r[-1] > 1e-10 or r[0] % 13 == 0]
    for i, menu in enumerate(
        [
            [[9] + [1] * 11, [2] * 10, [4, 4] + [1] * 12],
            [[1] * 12, [3] * 4, [6] * 2],
            [[6, 1, 1, 1, 1], [2] * 5, [4, 2, 2, 2]],
        ]
    ):
        y = np.stack([bank(c).sum(1) / sum(c) for c in menu])
        cases.append(
            (
                -1 - i,
                y,
                np.ones(len(menu[0])),
                np.array(menu[0]),
                regret(y).max(1).min(),
            )
        )
    rows = []
    for i, y, f, k, v in cases:
        plan = Planner(y)
        freq = np.zeros(len(Q))
        np.add.at(freq, abs(Q[:, None] - k[None, :]).argmin(0), f)
        freq /= freq.sum()
        for truth in ALL:
            for rep in range(4):
                rng = stream(i, truth, rep, "queries")
                noise = rng.uniform(-WIDTH, WIDTH, 16)
                uniform = rng.integers(len(Q), size=16)
                popular = rng.choice(len(Q), size=16, p=freq)
                for policy in [
                    "uniform",
                    "random",
                    "frequency",
                    "uncertainty",
                    "information",
                    "decision",
                    "minimax",
                ]:
                    path = list(observe(plan, truth, noise, policy, uniform, popular))
                    used = next((t for t, b, *_ in path if b <= 0.005), 17)
                    for t, b, actual, width, n, a in path:
                        if t in (0, 1, 2, 4, 8, 16):
                            rows.append(
                                (i, truth, rep, policy, t, b, actual, width, n, a, used)
                            )
    data = pd.DataFrame(
        rows,
        columns="id truth rep method budget remaining actual diameter n action first_certificate".split(),
    )
    save(data, "acquisition_paths.parquet")
    eligible = {i for i, y, f, k, v in cases if v > 0.005 and i >= 0}
    data["group"] = np.where(
        data.id < 0,
        "synthetic",
        np.where(data.id.isin(eligible), "uncertain", "resolved"),
    )
    data["certified"] = data.remaining <= 0.005
    g = data.groupby(["group", "method", "budget"])
    save(
        g.agg(
            cases=("id", "nunique"),
            traces=("id", "size"),
            remaining=("remaining", "mean"),
            actual=("actual", "mean"),
            diameter=("diameter", "mean"),
            certified=("certified", "mean"),
            restricted_queries=("first_certificate", "mean"),
        ).reset_index(),
        "measurement_efficiency.csv",
    )


if __name__ == "__main__":
    run()
