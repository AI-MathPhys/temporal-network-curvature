import itertools

import numpy as np


def optimize(blocks, cfg):
    # Resample whole periods to retain correlated delays and missing offers.
    # One circular period approximates steady-state periodic traffic.
    opt = cfg["optimizer"]
    period, win = cfg["publisher_period_ms"], cfg["validator_window_ms"]
    k, n = opt["target_capacity"], cfg["n_publishers"]
    bins = period // win
    grid = np.arange(0, period, opt["phase_grid_ms"])
    rng = np.random.default_rng(cfg["seed"] + 900000)

    def draw(count):
        sample = blocks[rng.integers(len(blocks), size=count)].reshape(-1, n)
        if not np.isfinite(sample).any(axis=0).all():
            raise ValueError("no calibration data for a publisher")
        return sample

    train = draw(opt["training_scenarios"])
    valid = np.isfinite(train)
    bucket = np.where(
        valid.T[:, None, :],
        ((np.nan_to_num(train.T[:, None, :]) + grid[None, :, None]) // win) % bins,
        bins,
    ).astype(int)
    cols = np.arange(len(train))
    uniform = np.arange(n) * period / n
    starts = [np.searchsorted(grid, uniform)]
    starts.extend(rng.integers(len(grid), size=(opt["random_starts"], n)))
    best = None
    for init in starts:
        x = init.copy()
        counts = np.zeros((len(train), bins + 1), dtype=np.int16)
        for j in range(n):
            counts[cols, bucket[j, x[j]]] += 1
        for _ in range(opt["maximum_sweeps"]):
            changed = False
            for j in rng.permutation(n):
                counts[cols, bucket[j, x[j]]] -= 1
                costs = ((counts[cols, bucket[j]] >= k) & valid[:, j]).sum(axis=1)
                if costs.min() < costs[x[j]]:
                    x[j] = costs.argmin()
                    changed = True
                counts[cols, bucket[j, x[j]]] += 1
            if not changed:
                break
        loss = int(np.maximum(counts[:, :bins] - k, 0).sum())
        if best is None or loss < best[0]:
            best = loss, grid[x]
    evaluation = draw(opt["evaluation_scenarios"])

    def predict(phases):
        ii, jj = np.where(np.isfinite(evaluation))
        arrival = (evaluation[ii, jj] + phases[jj]) // win
        c = np.bincount(ii * bins + arrival.astype(int) % bins)
        return {
            str(cap): float(np.maximum(c - cap, 0).sum() / len(ii))
            for cap in (1, 2, 4, 8)
        }

    return {
        "phases_ms": best[1].tolist(),
        "train_loss": float(best[0] / valid.sum()),
        "predicted_overflow": {
            name: predict(phase)
            for name, phase in [
                ("curvature_guided", best[1]),
                ("staggered", uniform),
                ("synchronized", np.zeros(n)),
            ]
        },
        "source": "uncapped F0 periodic blocks",
        "missing_rate_excluding_self": float(
            1 - np.isfinite(blocks).sum() / (len(blocks) * (blocks.shape[1] - 1) * n)
        ),
    }


def delay_aware(blocks, cfg):
    """Fit on median path delays, without capacity, window boundaries or guided outputs."""
    n = cfg["n_publishers"]
    period = cfg["publisher_period_ms"]
    opt = cfg["optimizer"]
    step = opt["phase_grid_ms"]
    grid = np.arange(0, period, step)
    g = len(grid)
    med = np.full(blocks.shape[1:], np.nan)
    for rx in range(len(med)):
        for pub in range(n):
            if pub == rx:
                continue
            x = blocks[:, rx, pub]
            x = x[np.isfinite(x)]
            if len(x) == 0:
                raise ValueError("missing path medians")
            med[rx, pub] = np.median(x)
    # For each pair of publishers, precompute crowding as a function of phase difference.
    penalty = np.zeros((n, n, g))
    sigma = cfg["competitor"]["kernel_ms"]
    for i, j in itertools.combinations(range(n), 2):
        delta = med[:, i] - med[:, j]
        z = (
            grid[:, None] + delta[np.isfinite(delta)] + period / 2
        ) % period - period / 2
        penalty[i, j] = np.exp(-0.5 * (z / sigma) ** 2).mean(axis=1)
        penalty[j, i] = penalty[i, j, (-np.arange(g)) % g]
    rng = np.random.default_rng(cfg["competitor"]["seed"])
    starts = [np.arange(n) * g // n, *rng.integers(g, size=(opt["random_starts"], n))]
    best = None
    for x in starts:
        for _ in range(opt["maximum_sweeps"]):
            changed = False
            for i in rng.permutation(n):
                costs = penalty[i, np.arange(n), (np.arange(g)[:, None] - x) % g].sum(
                    axis=1
                )
                if costs.min() < costs[x[i]] - 1e-12:
                    x[i] = costs.argmin()
                    changed = True
            if not changed:
                break
        cost = sum(
            penalty[i, j, (x[i] - x[j]) % g]
            for i, j in itertools.combinations(range(n), 2)
        )
        # The pair objective is invariant to a global rotation. Anchor publisher 0.
        candidate = (float(cost), grid[(x - x[0]) % g].tolist())
        if best is None or candidate < best:
            best = candidate
    return {"pair_cost": best[0], "phases_ms": best[1]}
