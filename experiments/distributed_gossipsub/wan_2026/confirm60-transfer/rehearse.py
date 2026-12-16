import json
import tempfile
from pathlib import Path

import numpy as np

from core.controller import trial
from core.design import ARMS, design
from core.model import fit


def simulated():
    rng = np.random.default_rng(51)
    delays = np.array(
        [[0, 36, 39, 70], [36, 0, 12, 37], [39, 12, 0, 43], [70, 37, 43, 0]]
    )
    b = delays[np.arange(32)[:, None] % 4, np.arange(16) % 4] + rng.uniform(
        0, 2, (50, 32, 16)
    )
    b[:, np.arange(16), np.arange(16)] = np.nan
    return b


def main():
    cfg, rows = design()
    vectors = fit(simulated(), cfg)["phases"]
    result = []
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        for stage in ("F4",):
            for arm in ARMS:
                r = next(
                    x for x in rows if x["stage"] == stage and x["schedule"] == arm
                )
                s = trial(
                    Path(tmp) / r["run_id"],
                    cfg,
                    r,
                    Path(
                        "worker.exe"
                        if __import__("os").name == "nt"
                        else "worker-linux-amd64"
                    ),
                    phases=vectors[arm],
                    short=True,
                )
                assert s["mode"] == "loopback_rehearsal" and not s["quality_ok"]
                assert (
                    s["counts"]["published"] == 48
                    and s["mesh_connected"]
                    and not s["counts"]["drops"]
                )
                item = {
                    "arm": arm,
                    "peers": r["n_nodes"],
                    "workers": s["workers"],
                    "published": s["counts"]["published"],
                    "mesh": s["mesh_connected"],
                    "drops": s["counts"]["drops"],
                }
                result.append(item)
                print(item, flush=True)
    Path("rehearsal.json").write_text(
        json.dumps(
            {
                "label": "Windows loopback only. Synthetic training data. No WAN results.",
                "checks": result,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
