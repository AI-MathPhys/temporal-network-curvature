"""Reconstruct the follow-up videos with the original camera calibration.

Only sources.csv, calibration and the first four archived results are inputs
from this directory. Videos and logs are identified by run ID and SHA-256.
"""
import argparse
import csv
from collections import defaultdict
import json
from pathlib import Path

import numpy as np

from analyze import analyze, compare_paths, save, table
from detect import sha
from geometry import dataset
from contacts import episodes, match
from geometry import map_xy

ROOT = Path(__file__).resolve().parent
PILOT = ROOT / "results"
SHORT = "tnc_v13_ps_910010"


def short_sensitivity(folder, cache, w, out):
    """Vary timing without choosing a delay that improves agreement."""
    rows = []
    for lag in [2.5, 3., 3.25, 3.5, 3.667, 3.75, 4., 4.25, 4.5, 5.]:
        d = dataset(folder, cache, partial_lag=lag)
        events = episodes(d["t"], map_xy(d, w))
        ref = d["log"]["encounters"]
        rows.append(dict(layout_to_start_s=lag, video_start_s=d["start"],
                         recorded_until_nominal_s=d["t"][-1], events=len(events),
                         matches_05s=len(match(events, ref, .5)),
                         matches_1s=len(match(events, ref, 1.))))
    table(out/"partial_timing.csv", rows)


def read_table(path):
    with path.open(newline="", encoding="utf8") as stream:
        return list(csv.DictReader(stream))


def bundle(batch, cache, out, seeds):
    sources = read_table(ROOT / "cohort/sources.csv")
    assert len(sources) == len({x["video_sha256"] for x in sources}) == 40
    cal = json.loads((PILOT / "calibration.json").read_text())
    w, base = [np.array(cal[k]) for k in ("weights", "baseline")]
    assert sorted(cal["training_runs"]) == sorted(x["run"] for x in sources if x["run"].endswith("910001"))
    out.mkdir(exist_ok=True, parents=True)
    tracks_dir = out / "tracks"
    tracks_dir.mkdir(exist_ok=True)
    for seed in seeds:
        tables = defaultdict(list)
        block, tracks = [], {}
        arms = sorted((s for s in sources if int(s["run"][-6:]) == seed), key=lambda s: s["run"])
        if len(arms) != 4 or seed == 910001:
            raise ValueError(seed)
        for source in arms:
            name = source["run"]
            folder = batch / "returned" / name
            # Frozen descriptive fallback from the four development recordings.
            # The short file has no navigation onset, so timing is less precise.
            d = dataset(folder, cache, partial_lag=3.667 if name == SHORT else None)
            for key in ("video_sha256", "log_sha256"):
                if d[key] != source[key]:
                    raise ValueError(f"Source changed: {name} {key}")
            if abs(float(source["seconds"]) - d["recording_s"]) > .002:
                raise ValueError(f"Duration mismatch: {name}")
            r, xy = analyze(d, w, base, tracks_dir, tables)
            r.pop("camera_weights")
            r.update(layout_s=d["layout_s"], partial=d["partial"],
                     final_nominal_s=d["t"][-1], trace_sha256=sha(tracks_dir / (name+".npz")))
            tables["runs"].append(r)
            tracks[name] = xy
            block.append(d)
            print(name, r["frames"], r["matched"], r["dwell_pass"], r["arrival_agreements"],
                  round(r["max_step_px"], 2), flush=True)
        tables["path_comparisons"] = compare_paths(block, tracks)
        # Per-block intermediate files allow resuming CPU-intensive work.
        save(cache / f"block_{seed}.json", dict(tables))
        if seed == 910010:
            short_sensitivity(batch/"returned"/SHORT, cache, w, out)


def collect(cache, out):
    from summarize import report
    data = defaultdict(list)
    for key in ("episodes", "misses", "edges", "visits", "endpoints", "path_comparisons", "sensitivity"):
        data[key] = read_table(PILOT / (key + ".csv"))
    for r in json.loads((PILOT / "summary.json").read_text())["runs"]:
        r.pop("camera_weights")
        p = PILOT / (r["run"] + ".npz")
        r.update(partial=False, final_nominal_s=float(np.load(p)["nominal_s"][-1]), trace_sha256=sha(p))
        data["runs"].append(r)
    for seed in range(910002, 910011):
        for key, entries in json.loads((cache / f"block_{seed}.json").read_text()).items():
            data[key].extend(entries)
    for key, rows in data.items():
        if key == "runs":
            save(out / "run_details.json", rows)
        elif rows:
            table(out / (key + ".csv"), rows)
        elif key == "misses":
            (out / "misses.csv").write_bytes((PILOT / "misses.csv").read_bytes())
    report(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=Path, default=ROOT.parent)
    parser.add_argument("--cache", type=Path, default=Path("cache"))
    parser.add_argument("--out", type=Path, default=ROOT / "cohort")
    parser.add_argument("--seeds", type=int, nargs="+")
    parser.add_argument("--collect", action="store_true")
    args = parser.parse_args()
    if not args.collect:
        bundle(args.batch, args.cache, args.out, args.seeds or range(910002, 910011))
    if args.collect or not args.seeds:
        collect(args.cache, args.out)
