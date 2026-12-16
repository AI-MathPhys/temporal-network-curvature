"""Geography diagnostics, fixed before any wide-area observations."""

from collections import Counter
from itertools import product
import numpy as np
from .design import ARMS


def route_counts(cfg, n, plan, delivered):
    layout = cfg["infrastructure"]["hosts"]
    sites = cfg["sites"]
    if layout != sites * 2 or len(set(sites)) != 4:
        raise ValueError("unexpected worker geography")
    home = [layout[i % 8] for i in range(n)]
    sizes = Counter(home)
    messages = Counter(home[p] for _, p in plan)
    routes = {
        (a, b): {
            "total": messages[a] * (sizes[b] - int(a == b)),
            "by140": 0,
            "by200": 0,
            "observed": 0,
        }
        for a, b in product(sites, repeat=2)
    }
    for (i, mid), (at, sent) in delivered.items():
        pub = plan[mid - 1][1]
        if i == pub:
            raise ValueError("self delivery")
        r = routes[home[pub], home[i]]
        r["observed"] += 1
        r["by140"] += int(at - sent <= 140_000_000)
        r["by200"] += int(at - sent <= 200_000_000)
    if any(
        not 0 <= r["by140"] <= r["by200"] <= r["observed"] <= r["total"]
        for r in routes.values()
    ):
        raise ValueError("invalid counts")
    return {a + "->" + b: r for (a, b), r in routes.items()}


def interval(ds):
    # One bootstrap draw samples complete topology blocks, never individual messages.
    rng = np.random.default_rng(60121427)
    x = np.asarray(ds, dtype=float)
    if len(x) < 2:
        return None
    sample = x[rng.integers(0, len(x), size=(10000, len(x)))]
    return np.percentile(sample.mean(axis=1), [2.5, 97.5]).tolist()


def breakdown(blocks):
    if not blocks:
        return {}
    keys = list(next(iter(blocks.values()))[ARMS[0]]["routes"])
    groups = {k: [k] for k in keys}
    groups.update(
        all_routes=keys,
        singapore_cross=[k for k in keys if k.count("sgp1") == 1],
        other_routes=[k for k in keys if k.count("sgp1") != 1],
    )
    output = {}
    for label, routes in groups.items():
        arm_totals = {}
        for a in ARMS:
            counts = Counter()
            for b in blocks.values():
                for route in routes:
                    counts.update(b[a]["routes"][route])
            arm_totals[a] = {
                "opportunities": counts["total"],
                **{
                    k + "_pct": 100 * counts[k] / counts["total"]
                    for k in ("by140", "by200", "observed")
                },
            }
        output[label] = arm_totals
    return output
