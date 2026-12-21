"""Exercise the actual production kernels on every three-event stream on a triangle."""

import itertools as it
from pathlib import Path
import sys, json
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from temporal_curvature.strict_time import (
    contagion_simple_strict as si,
    exact_twohop_and_bounds_strict as bounds,
    temporal_dmp_si_strict as dmp,
    contagion_group_unit_strict as group,
)
from temporal_curvature.twohop import contagion_simple as legacy


def oracle(t, e, s, mask):
    reach = {s}
    for tick in sorted(set(t)):
        nxt = set()
        for j, edge in enumerate(e):
            if mask[j] and t[j] == tick and reach.intersection(edge):
                nxt.update(edge)
        reach |= nxt
    return len(reach)


def main():
    stage = (
        ROOT / "experiments/theory_benchmarks/exp_atlas381_stage2_spreading.py"
    ).read_text(encoding="utf8")
    assert "from temporal_curvature.strict_time import" in stage
    for func in [si, dmp, bounds, group]:
        assert func.__name__ + "(" in stage
    assert "import exp_atlas381_stage2_spreading as sim" in (
        ROOT / "experiments/atlas_corrections/evaluate_revision.py"
    ).read_text(encoding="utf8")
    count = bad = old = gm = dm = 0
    maxerr = 0.0
    for e in it.product([(0, 1), (0, 2), (1, 2)], repeat=3):
        for tt in [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2)]:
            for s in range(3):
                time, ptr, flat = (
                    np.array(tt, float),
                    np.arange(0, 8, 2, dtype=np.int64),
                    np.array(e, dtype=np.int64).ravel(),
                )
                args = (time, ptr, flat, 3)
                true = oracle(tt, e, s, [1, 1, 1])
                bad += int(si(*args, 1.0, 3.0, s, 13) != true)
                old += int(legacy(*args, 1.0, 3.0, s, 13) != true)
                gm += int(group(*args, 1.0, 3.0, s, 13, 0) != true)
                dm += int(abs(dmp(*args, 3.0, s, 1.0, 50000) - true) > 1e-10)
                p = 0.4
                truth = sum(
                    oracle(tt, e, s, m) * p ** sum(m) * (1 - p) ** (3 - sum(m))
                    for m in it.product(range(2), repeat=3)
                )
                exact = bounds(*args, 3.0, s, p, 50000)[5]
                maxerr = max(maxerr, abs(truth - exact))
                count += 1
    out = dict(
        stream_sources=count,
        realizations=count * 8,
        si_errors=bad,
        legacy_differences=old,
        group_mode0_errors=gm,
        dmp_unit_errors=dm,
        exact_error=maxerr,
    )
    print(out, flush=True)
    f = ROOT / "data/pollination/timing.json"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
