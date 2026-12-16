"""Fit phase policy to uncapped F1 receiver windows. No cloud access."""

import itertools
import json

import numpy as np

from .controller import records
from .design import ARMS, REGIONS


def sample_blocks(root, rows):
    blocks = []
    for r in rows:
        if r["stage"] != "F1" or r["val_cap"] or r["schedule"] == "bursty":
            continue
        path = root / r["run_id"]
        events = json.loads((path / "manifest.json").read_text())["start"]["Schedule"]
        block = np.full(
            (r["messages_per_publisher"], r["n_nodes"], r["n_publishers"]), np.nan
        )
        for _, node in records(path):
            for e in node["events"] or []:
                if e["Kind"] == "accept":
                    period_ns = (
                        int(r["measurement_seconds"] * 1e9)
                        // r["messages_per_publisher"]
                    )
                    period = events[e["ID"] - 1][0] // period_ns
                    block[period, node["peer"], e["Pub"]] = (e["At"] - e["Sent"]) / 1e6
        blocks.append(block)
    return np.concatenate(blocks)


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
        "source": "uncapped F1 periodic blocks",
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


def overflow(blocks, phase, cfg):
    n = cfg["n_publishers"]
    flat = blocks.reshape(-1, n)
    i, j = np.where(np.isfinite(flat))
    width = cfg["validator_window_ms"]
    bins = cfg["publisher_period_ms"] // width
    arrival = ((flat[i, j] + np.asarray(phase)[j]) // width).astype(int) % bins
    counts = np.bincount(i * bins + arrival)
    return float(
        np.maximum(counts - cfg["optimizer"]["target_capacity"], 0).sum() / len(i)
    )


def grouped(blocks, cfg):
    n = cfg["n_publishers"]

    def candidates():
        for cities in itertools.permutations(cfg["sites"]):
            pubs = sorted(range(n), key=lambda p: cities.index(REGIONS[p % 8]))
            for d in cfg["grouped"]["rotations_ms"]:
                ph = [pubs.index(i) * 25 + d for i in range(n)]
                yield overflow(blocks, ph, cfg), cities, d, ph

    loss, cities, d, ph = min(candidates())
    return {
        "phases_ms": ph,
        "region_order": list(cities),
        "rotation_ms": d,
        "overflow": loss,
    }


def fit(blocks, cfg):
    if blocks.ndim != 3 or blocks.shape[1:] != (32, 16) or not len(blocks):
        raise ValueError("expected 32 receivers, 16 publishers")
    if np.isinf(blocks).any() or any(
        np.isfinite(blocks[:, i, i]).any() for i in range(16)
    ):
        raise ValueError("invalid self/delay records")
    competitor = delay_aware(blocks, cfg)
    baseline = grouped(blocks, cfg)
    guided = optimize(blocks, cfg)
    vectors = dict(
        zip(
            ARMS,
            [
                list(range(0, 400, 25)),
                baseline["phases_ms"],
                competitor["phases_ms"],
                guided["phases_ms"],
            ],
        )
    )
    return {
        "phases": vectors,
        "grouped_fit": baseline,
        "competitor_fit": competitor,
        "guided_fit": guided,
        "training_overflow": {
            arm: overflow(blocks, p, cfg) for arm, p in vectors.items()
        },
    }
