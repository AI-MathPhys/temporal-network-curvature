"""Fit phase policy to uncapped F1 receiver windows. No cloud access."""

import itertools
import json

import numpy as np

from .controller import records
from .design import digest, write


def load_result(path, row, binary_sha):
    files = json.loads((path / "checksums.json").read_text())
    required = {"summary.json", "post.json", "manifest.json", "resources.json"}
    m = json.loads((path / "manifest.json").read_text())
    required.update(f"{i}.jsonl.gz" for i in range(len(m["specs"])))
    if not required <= files.keys() or any(
        digest((path / k).read_bytes()) != files[k] for k in required
    ):
        raise ValueError(f"corrupt result: {path}")
    summary = json.loads((path / "summary.json").read_text())
    if (
        m["mode"] != "digitalocean_live"
        or m["trial"] != row
        or m["worker"] != binary_sha
        or not summary["quality_ok"]
        or summary["run"] != row["run_id"]
    ):
        raise ValueError(f"invalid trial (mode, worker, protocol or quality): {path}")
    return summary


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


def freeze(root, cfg, rows, binary_sha, design_sha):
    files = {}
    for row in rows:
        folder = root / row["run_id"]
        if row["requires_prediction_lock"]:
            if folder.exists():
                raise ValueError("holdouts already started")
            continue
        load_result(folder, row, binary_sha)
        files[folder.name] = digest((folder / "checksums.json").read_bytes())
    fit = optimize(sample_blocks(root, rows), cfg)
    lock = root / "predictions.json"
    write(lock, dict(fit, calibration=files, worker=binary_sha, design=design_sha))
    print("Record this SHA-256 before holdouts:", digest(lock.read_bytes()))


def report(root, rows, binary_sha):
    # Only complete matched pairs, held separate by stage and capacity.
    results = {}
    for row in rows:
        if (
            row["schedule"] not in ("curvature_guided", "staggered")
            or not row["requires_prediction_lock"]
        ):
            continue
        folder = root / row["run_id"]
        if not folder.exists():
            continue
        s = load_result(folder, row, binary_sha)
        cell = (row["stage"], row["val_cap"])
        results.setdefault(cell, {}).setdefault(row["replicate"], {})[
            row["schedule"]
        ] = s["deadline_reach"]
    for cell, reps in sorted(results.items()):
        delta = [
            v["curvature_guided"] - v["staggered"] for v in reps.values() if len(v) == 2
        ]
        if len(delta) != 10:
            print(cell, "incomplete", len(delta))
            continue
        null = np.array(list(itertools.product((-1, 1), repeat=len(delta)))) @ delta
        print(
            cell,
            {
                "n": len(delta),
                "mean_delta": float(np.mean(delta)),
                "two_sided_p": float(np.mean(abs(null) >= abs(sum(delta)) - 1e-12)),
            },
        )
