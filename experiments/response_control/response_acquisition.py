"""T5. Bounded uniform measurements of Psi(q)/q. Enumerate interval arrangements."""

from functools import lru_cache

import numpy as np

Q = np.array([2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128])
WIDTH = 0.055


def bank(c):
    c = np.array(c, float)
    return np.array(
        [
            *[np.minimum(k, c) for k in [1, 2, 3, 4, 5, 6, 8, 12, 16, 32, 64, 128]],
            *[(1 - np.exp(-p * c)) / (1 - np.exp(-p)) for p in [0.02, 0.1, 0.5]],
            *[(1 + s) * c / (c + s) for s in [2, 10]],
            c,
        ]
    )


OBS = bank(Q) / Q
ALL = tuple(range(len(OBS)))


@lru_cache(None)
def branches(active, q):
    # Closed endpoints matter for adversarial guarantees even with zero probability.
    x = OBS[list(active), q]
    endpoints = np.unique(np.r_[x - WIDTH, x + WIDTH])
    lengths = np.diff(endpoints)
    out = {}
    for z, span in zip(
        np.r_[endpoints, endpoints[:-1] + lengths / 2],
        np.r_[np.zeros_like(endpoints), lengths],
    ):
        child = tuple(i for i in active if abs(OBS[i, q] - z) <= WIDTH + 1e-12)
        if child:
            out[child] = out.get(child, 0.0) + span * len(child) / (
                2 * WIDTH * len(active)
            )
    assert abs(sum(out.values()) - 1) < 1e-8
    return list(out.items())


class Planner:
    def __init__(self, Y):
        self.Y = Y
        self.R = Y.max(0) - Y
        self.cache = {}
        self.picks = {}

    def stats(self, active):
        if active not in self.cache:
            r = self.R[:, active].max(1)
            a = int(r.argmin())
            # residual ambiguity of maximizers using a common deterministic tie rule
            n = np.unique(self.Y[:, active].argmax(0), return_counts=True)[1]
            f = n / n.sum()
            self.cache[active] = (
                a,
                float(r[a]),
                float(-f @ np.log(f)),
                float(np.ptp(OBS[list(active)], axis=0).max()),
            )
        return self.cache[active]

    def choice(self, active, policy):
        if active not in self.picks:
            spread = np.ptp(OBS[list(active)], axis=0)
            scores = []
            for q in range(len(Q)):
                kids = branches(active, q)
                stats = [(self.stats(c), prob, len(c)) for c, prob in kids]
                worst = max(s[1] for s, _, _ in stats)
                mean = sum(p * s[1] for s, p, n in stats)
                scores.append(
                    (
                        worst,
                        mean,
                        sum(p * np.log(n) for s, p, n in stats),
                        sum(p * s[2] for s, p, n in stats),
                    )
                )
            self.picks[active] = dict(
                minimax=min(range(len(Q)), key=lambda i: scores[i][:3]),
                uncertainty=int(spread.argmax()),
                information=int(np.argmin(np.array(scores)[:, 2])),
                decision=int(np.argmin(np.array(scores)[:, 3])),
            )
        return self.picks[active][policy]


def observe(plan, truth, noise, policy, random_q, freq_q):
    active = ALL
    for t in range(17):
        a, b, h, diameter = plan.stats(active)
        assert truth in active and plan.R[a, truth] <= b + 1e-10
        yield t, b, plan.R[a, truth], diameter, len(active), a
        if t == 16:
            break
        if policy == "uniform":
            j = t
        elif policy == "random":
            j = random_q[t]
        elif policy == "frequency":
            j = freq_q[t]
        else:
            j = plan.choice(active, policy)
        z = OBS[truth, j] + noise[t]
        active = tuple(c for c in active if abs(OBS[c, j] - z) <= WIDTH + 1e-12)
