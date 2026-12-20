"""A four-region, finite-buffer FIFO stress test with exogenous one-way delay.
16 publishers, one item per 400 ms, one copy per region, no retransmissions.
"""

from numba import njit

from common_rc import dump, np, save, stream

RTT = np.array(
    [[1, 39, 58, 134], [39, 1, 15, 83], [58, 15, 1, 92], [134, 83, 92, 1]], float
)
DELAY = np.repeat(RTT / 2, 4, axis=0)


def schedules():
    paced = np.arange(16) * 25.0
    delay = (paced - DELAY.mean(1)) % 400

    # Conventional greedy balancing against forecast per-route occupancy.
    def improve(initial, score):
        a = initial.copy()
        for k in range(2):
            for j in range(16):
                picks = np.arange(0, 400, 12.5)
                vals = []
                for x in picks:
                    a[j] = x
                    codes = ((a[:, None] + DELAY) % 400 // 25).astype(int) + np.arange(
                        4
                    ) * 16
                    occ = np.bincount(codes.ravel(), minlength=64)
                    vals.append(score(occ))
                a[j] = picks[np.argmin(vals)]
        return a

    balance = improve(paced, lambda z: z @ z)
    guided = improve(delay, lambda z: np.maximum(z - 1, 0).sum())
    return dict(
        burst=np.zeros(16),
        pace=paced,
        delay=delay,
        balance=balance,
        guided=guided,
        queue=delay,
    )


@njit(cache=True)
def service(t, work, buf, start):
    finish = np.empty(len(t))
    kept = 0
    sojourn = np.zeros(len(t))
    for j in np.argsort(t):
        if kept >= buf and finish[kept - buf] > t[j]:
            continue
        end = max(t[j], finish[kept - 1] if kept else 0.0) + work[j]
        finish[kept] = end
        sojourn[j] = end - start[j]
        kept += 1
    return sojourn


def run():
    rows = []
    actions = schedules()
    dump({k: x.tolist() for k, x in actions.items()}, "queue_phases.json")
    C = 32
    for b in range(48):
        rng = stream(b, "queues")
        route = DELAY * rng.uniform(0.7, 1.4, (1, 4))
        noise = np.maximum(0.1, route + rng.normal(0, 3, (C, 16, 4)))
        # Shared shocks coalesce arrivals behind a congested link.
        shocks = rng.random((C, 1, 4)) < 0.25
        gates = shocks * rng.uniform(75, 295, (C, 1, 4))
        service_noise = rng.lognormal(-0.5 * 0.45**2, 0.45, (C, 16, 4))
        for regime, scale in [("light", 13.0), ("busy", 23.0), ("varying", 19.0)]:
            factor = (
                np.where(np.arange(C) % 8 < 4, 1.6, 0.65)
                if regime == "varying"
                else np.ones(C)
            )
            work = service_noise * scale * factor[:, None, None]
            for name, x in actions.items():
                phase = np.tile(x, (C, 1))
                if name == "queue":
                    # Online controller knows current service regime and delayed backlog feedback only.
                    state = np.zeros(4)
                    for j in range(C):
                        shifts = np.linspace(0, np.clip(state.mean(), 0, 120), 16)[::-1]
                        order = np.argsort(x)
                        phase[j, order] = np.minimum(399, x[order] + shifts)
                        state = np.maximum(0, state + work[j].sum(0) - 400)
                base = 400 * np.arange(C)[:, None, None]
                send = base + phase[:, :, None]
                arr = base + np.maximum(phase[:, :, None] + noise, gates)
                for buffer in [2, 8, 32]:
                    result = np.concatenate(
                        [
                            service(
                                arr[:, :, i].ravel(),
                                work[:, :, i].ravel(),
                                buffer,
                                send.ravel(),
                            )
                            for i in range(4)
                        ]
                    )
                    live = result[result > 0]
                    rows.append(
                        dict(
                            block=b,
                            load=regime,
                            policy=name,
                            buffer=buffer,
                            throughput=len(live) / (C * 0.4),
                            admission=len(live) / len(result),
                            deadline=((result > 0) & (result <= 120)).mean(),
                            p95_ms=np.quantile(live, 0.95),
                            p99_ms=np.quantile(live, 0.99),
                            offered=len(result),
                            busy_ms=work.ravel()[
                                result.reshape(4, C, 16).transpose(1, 2, 0).ravel() > 0
                            ].sum(),
                        )
                    )
    save(rows, "queue_results.parquet")


if __name__ == "__main__":
    run()
