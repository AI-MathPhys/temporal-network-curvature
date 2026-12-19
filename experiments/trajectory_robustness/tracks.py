"""Reconstruct zebrafish dyads and corrected three-cell systems without joining graphs."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd
from episodes import definitions, examples, reconstruct
from metrics import count_hist, descriptors, summarize


def read_track(archive, member, fish):
    with ZipFile(archive) as z, z.open(member) as f:
        if fish:
            cols = [
                f"fish{i}_{part}_{axis}"
                for i in (1, 2)
                for part in ("head", "pec")
                for axis in "xyz"
            ]
            table = pd.read_csv(
                f, usecols=["frame_index"] + cols, dtype={c: np.float32 for c in cols}
            )
            assert np.array_equal(table.frame_index, np.arange(len(table)))
            arr = table[cols].to_numpy().reshape(-1, 2, 2, 3)
            return arr[:, :, 1], arr[:, :, 0] - arr[:, :, 1], "1,2"
        table = pd.read_csv(f)
        assert not table.duplicated(["particle", "frame"]).any()
        ids = sorted(table.particle.unique())
        assert len(ids) == 3 and table.frame.min() >= 0
        idx = pd.MultiIndex.from_product([range(int(table.frame.max()) + 1), ids])
        coords = table.set_index(["frame", "particle"])[["x", "y"]].reindex(idx)
        return coords.to_numpy().reshape(-1, 3, 2) * 0.66, None, ",".join(map(str, ids))


def process(task):
    archive, member, folder, fish, unit, state, group = task
    folder.mkdir(parents=True, exist_ok=True)
    pos, heading, ids = read_track(archive, member, fish)
    scale = 1 / 140 if fish else 10
    events = reconstruct(pos, heading)
    events["duration"] = (events.stop - events.start) * scale
    events.to_csv(folder / "events.csv.gz", index=False)
    targets = examples(pos, heading, events)
    targets.assign(unit=unit, group=group, state=state).to_csv(
        folder / "response.csv.gz", index=False
    )
    info = {
        "unit": unit,
        "group": group,
        "state": state,
        "member": member,
        "frames": len(pos),
        "ids": ids,
        "jointly_observed": np.isfinite(pos).all(axis=(1, 2)).sum(),
        "predictions": len(targets),
    }
    pd.DataFrame([info]).to_csv(folder / "audit.csv", index=False)
    print(unit, len(pos), len(events), flush=True)


def tasks_for(root, work, kind, subset):
    fish = kind == "fish"
    if fish:
        base = root / "raw/Zenodo_zebrafish_intervention/zenodo-18569873"
        metadata = pd.read_csv(base / "metadata.csv").set_index("experiment_id")
        assert metadata.index.is_unique
        files = [
            base / f"tracks_{v}.zip" for v in (subset or ["mecp2", "fgfr1a", "wt"])
        ]
    else:
        files = [
            root
            / "raw/Zenodo_cellular_interaction_pilots/zenodo-21241713/Experimental_data.zip"
        ]
    seen = set()
    for archive in files:
        with ZipFile(archive) as z:
            for member in sorted(z.namelist()):
                if not member.endswith(".csv") or "__MACOSX" in member:
                    continue
                if fish:
                    unit = group = Path(member).stem
                    row = metadata.loc[unit]
                    state = "/".join([archive.stem[7:], row.cage, row.fish_sex])
                else:
                    if "/corrected_tracks/" not in member:
                        continue
                    state = member.split("/")[1]
                    unit = state + "_" + Path(member).stem.split("-tracking")[0]
                    group = state + "_" + Path(member).stem.split("-")[0]
                assert unit not in seen
                seen.add(unit)
                yield archive, member, work / kind / unit, fish, unit, state, group
    if fish and not subset:
        assert seen == set(metadata.index)
    assert seen


def collect(tasks, out, fish):
    records, features, audits, responses = [], [], [], []
    for _, _, folder, _, unit, _, _ in tasks:
        audit = pd.read_csv(folder / "audit.csv")
        assert audit.unit.item() == unit
        audits.append(audit)
        length = audit.frames.item()
        frame = pd.read_csv(folder / "events.csv.gz")
        responses.append(pd.read_csv(folder / "response.csv.gz"))
        for name in definitions(fish):
            selected = frame[frame.view == name]
            events = selected[selected.left == False]
            desc = descriptors(events, 2 if fish else 3, 1 / 140 if fish else 10)
            features.append(
                dict(
                    unit=unit,
                    view=name,
                    left_excluded=len(selected) - len(events),
                    right_censored=events.right.sum(),
                    **desc,
                )
            )
            for width in [60, 120, 240]:
                size = width * 140 if fish else width // 10
                records.append(
                    {
                        "unit": unit,
                        "view": name,
                        "width": width,
                        "hist": count_hist(events, length, size),
                    }
                )
    out.mkdir(parents=True, exist_ok=True)
    pd.concat(audits).to_csv(out / "recordings.csv", index=False)
    pd.DataFrame(features).to_csv(out / "features.csv", index=False)
    summarize(pd.DataFrame(records), out)
    from prediction import validate

    validate(pd.concat(responses, ignore_index=True), out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("kind", choices=["fish", "cells"])
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--prepare-only", nargs="+", choices=["mecp2", "fgfr1a", "wt"])
    parser.add_argument(
        "--reuse",
        action="store_true",
        help="Reuse local intermediate tables from this version",
    )
    args = parser.parse_args()
    tasks = list(tasks_for(args.root, args.work, args.kind, args.prepare_only))
    todo = [t for t in tasks if not (args.reuse and (t[2] / "audit.csv").exists())]
    if todo:
        with ProcessPoolExecutor(args.workers) as pool:
            list(pool.map(process, todo))
    if not args.prepare_only:
        collect(tasks, args.work / "results" / args.kind, args.kind == "fish")
