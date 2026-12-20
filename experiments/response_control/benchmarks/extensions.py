"""Independent identification LP, hardware and timing diagnostics."""

from itertools import product

from scipy.optimize import linprog

from common_rc import OUT, REPO, dump, np, pd, save
from rank_regret import regret
from robust_mixture import solve


def witness(Y, obs, noise, A=None, b=None):
    """Guaranteed residual pure regret for one scalar query under polytope constraints."""
    m, k = Y.shape
    equality = np.c_[np.kron(np.eye(m), np.ones((1, k))), np.zeros((m, 2))]
    base = []
    rhs = []
    for a in range(m):
        pos = slice(a * k, (a + 1) * k)
        for sign in [-1.0, 1.0]:
            row = np.zeros(m * k + 2)
            row[pos] = sign * obs
            row[-2] = -sign
            base.append(row)
            rhs.append(noise)
        if A is not None:
            for coef, budget in zip(A, b):
                row = np.zeros(m * k + 2)
                row[pos] = coef
                base.append(row)
                rhs.append(budget)
    best = 0.0
    for enemies in product(*[[i for i in range(m) if i != j] for j in range(m)]):
        rows = list(base)
        for a, e in enumerate(enemies):
            row = np.zeros(m * k + 2)
            row[a * k : (a + 1) * k] = Y[a] - Y[e]
            row[-1] = 1
            rows.append(row)
        res = linprog(
            -np.eye(1, m * k + 2, m * k + 1)[0],
            A_ub=rows,
            b_ub=rhs + [0.0] * m,
            A_eq=equality,
            b_eq=np.ones(m),
            bounds=[(0, None)] * (m * k) + [(None, None)] * 2,
        )
        if not res.success:
            raise ValueError(res.message)
        best = max(best, -res.fun)
    return best


def example():
    a = [[5, 1, 1, 1], [3, 3, 2]]
    K = np.arange(1, 6)
    Y = np.array([np.minimum(np.array(r)[:, None], K).sum(0) / 8 for r in a])
    rows = []
    for q in range(1, 6):
        for radius in [0.0, 0.025, 0.055, 0.1]:
            start = regret(Y).max(1).min()
            left = witness(Y, np.minimum(q, K) / q, radius)
            rows.append(
                dict(
                    q=q, error=radius, initial=start, remaining=left, value=start - left
                )
            )
    save(rows, "continuous_query_game.csv")


def robots():
    p = (
        REPO
        / "experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/hardware_40/runs.csv"
    )
    x = (
        pd.read_csv(p).pivot(index="seed", columns="arm", values="arrived")[
            ["PS", "PU", "RS", "RU"]
        ]
        / 6
    )
    assert x.shape == (10, 4)
    Y = x.values.reshape(10, 2, 2)
    r = []
    for j, row in enumerate(Y):
        fit = solve(np.delete(Y, j, 0).mean(0))[0]
        a = fit @ row
        r.append(
            dict(
                seed=x.index[j],
                share_rotating=fit[1],
                single=a[0],
                multi=a[1],
                PS=row[0, 0],
                PU=row[0, 1],
                RS=row[1, 0],
                RU=row[1, 1],
            )
        )
    z = save(r, "robotarium_transfer.csv")
    V = Y.mean(0)
    worst = regret(V).max(1)
    dump(
        dict(
            rotating=solve(V)[0][1],
            pure=min(worst),
            mixed=solve(V)[1],
            loo=max(V.max(0) - z[["single", "multi"]].mean(axis=0).values),
        ),
        "robotarium_summary.json",
    )


def robustness():
    held = (
        pd.read_parquet(OUT / "heldout.parquet")
        .query("3<=id<354 and part=='test' and menu=='open'")
        .merge(pd.read_csv(OUT / "sources.csv"))
    )
    f = held.groupby(["family", "method", "d", "budget"]).worst.mean().reset_index()
    save(
        f.groupby(["method", "d", "budget"])
        .worst.agg(["size", "mean", "median", "max"])
        .reset_index(),
        "sweep.csv",
    )
    # Exact estimate support flags for changes in preferred local response, including ties.
    env = pd.read_parquet(OUT / "envelopes.parquet")
    switches = []
    for (i, b), g in env.query("id<354").groupby(["id", "budget"]):
        if len(g) < 2:
            continue
        for version in ["pure", "single", "two_hit"]:
            scores = []
            for r in g.itertuples():
                scores.append(
                    -regret(1 - np.stack(r.loss)).max(1)
                    if version == "pure"
                    else (r.hit1 if version == "single" else r.hit2)
                )
            R = regret(np.stack(scores).T)
            switches.append(
                dict(
                    id=i,
                    budget=b,
                    objective=version,
                    horizons=len(g),
                    no_common_winner=R.max(1).min() > 1e-10,
                    unavoidable=R.max(1).min(),
                )
            )
    save(switches, "deadline_switches.csv")
    # Hardware-relevant population and application figures, kept separate from new measurements.
    hh = pd.read_csv(REPO / "data/fig45_exp9_hetero_gossipsub.csv")
    save(
        hh.groupby(["suite", "controller"])
        .agg(
            n=("observed_admit", "size"),
            maximum_error=("hetero_abs_err", "max"),
            success=("frac_reached_deadline", "mean"),
            throughput=("throughput_deliv_per_s", "mean"),
            switches=("adaptive_switches", "mean"),
        )
        .reset_index(),
        "heterogeneous_sensitivity.csv",
    )


if __name__ == "__main__":
    example()
    robots()
    robustness()
