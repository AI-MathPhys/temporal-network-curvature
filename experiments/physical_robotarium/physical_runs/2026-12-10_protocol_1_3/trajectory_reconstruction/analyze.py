"""Offline Robotarium 1.3 video reconstruction and log comparison."""

import argparse
import csv
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.spatial.distance import cdist

from contacts import episodes, match
from geometry import basis, dataset, fit, map_xy


def save(path, obj):
    path.write_text(
        json.dumps(obj, indent=2, allow_nan=False, default=lambda x: x.item()) + "\n",
        encoding="utf8",
    )


def table(path, rows):
    if not rows:
        raise ValueError(f"empty {path}")
    with path.open("w", newline="", encoding="utf8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def stats(x):
    a = np.array(x, float)
    return {
        "n": len(a),
        "mean": a.mean(),
        "median": np.median(a),
        "p95": np.percentile(a, 95),
        "maximum": a.max(),
    }


def minima(t, z):
    i, j = np.triu_indices(8, 1)
    distances = np.linalg.norm(z[:, i] - z[:, j], axis=-1)
    k, l = np.unravel_index(distances.argmin(), distances.shape)
    return {
        "pair": [i[l], j[l]],
        "min_m": distances[k, l],
        "time_s": t[k],
        "frames_under_20cm": np.sum(distances.min(axis=1) < 0.2),
    }


def window(t, e, shift=0):
    # Include both bracketing samples. For a negative shift at trial start
    # use the first available full dwell instead of a shortened window.
    i = max(0, np.searchsorted(t, e["start_s"] + shift, side="right") - 1)
    j = max(i + 8, np.searchsorted(t, e["time_s"] + shift))
    if j >= len(t) or t[j] - t[i] < 0.30:
        raise ValueError("Incomplete dwell")
    return slice(i, j + 1)


def norm(a):
    return np.linalg.norm(a, axis=-1)


def analyze(d, w, base, out, tables):
    name = d["run"]
    h = d["log"]
    t = d["t"]
    par = h["parameters"]
    if (
        par["encounter_radius_m"],
        par["separation_radius_m"],
        par["encounter_min_duration_s"],
        par["arrival_tolerance_m"],
        par["dt_s"],
        h["information_duration_s"],
        h["navigation_duration_s"],
    ) != (0.46, 0.54, 0.30, 0.28, 0.033, 300.003, 59.994):
        raise ValueError("Unexpected protocol")
    xy = map_xy(d, w)
    body = basis(d["p"]) @ w[:16].reshape(2, -1).T
    info = t < h["information_duration_s"]
    partial = d.get("partial", False)
    if partial:
        if not info.all() or t[-1] <= h["tour_completion_s"] + 1:
            raise ValueError("Incomplete tours or unexpected navigation")
    elif t[-1] < 359.95:
        raise ValueError("Truncated video cannot supply a deadline endpoint")
    if not np.all(np.isfinite(xy)) or np.max(np.diff(t)) > 0.041:
        raise ValueError("Incomplete record")
    np.savez_compressed(
        out / (name + ".npz"),
        frame=d["index"],
        video_s=d["video"],
        nominal_s=t,
        raw_center_px=d["raw"],
        chassis_m=body,
        xy_m=xy,
        heading_rad=d["angle"],
        marker_score=d["quality"],
        glare_recovery=d["recovered"],
        assignment_margin_px=d["gap"],
        information_phase=info,
    )
    end = np.array(h["final_poses"]).T
    err = norm(xy[-1] - end[:, :2])
    no_offset = norm(map_xy(d, base)[-1] - end[:, :2])
    yaw = abs(np.rad2deg(np.angle(np.exp(1j * (d["angle"][-1] - end[:, 2])))))
    targets = np.array(par["target_center_m"]) + par["slot_radius_m"] * np.stack(
        [np.cos(np.arange(8) * np.pi / 4), np.sin(np.arange(8) * np.pi / 4)], axis=1
    )
    miss = norm(xy[-1] - targets)
    nearest = cdist(xy[-1], end[:, :2]).argmin(axis=1)
    cues = Counter(e["receiver"] for e in h["exchanges"])
    conf = np.array([True, True] + [False] * 6)
    for e in h["exchanges"]:
        conf[e["receiver"]] = e["confident"]
    for j in range(0 if partial else 8):
        tables["endpoints"].append(
            {
                "run": name,
                "robot": j,
                "x_m": xy[-1, j, 0],
                "y_m": xy[-1, j, 1],
                "log_x_m": end[j, 0],
                "log_y_m": end[j, 1],
                "error_mm": err[j] * 1000,
                "uncorrected_error_mm": no_offset[j] * 1000,
                "heading_error_deg": yaw[j],
                "nearest_log_id": nearest[j],
                "target_error_m": miss[j],
                "log_target_error_m": h["per_robot_error_m"][j],
                "within_radius": miss[j] <= 0.28,
                "log_confident": conf[j],
                "log_arrived": h["per_robot_arrived"][j],
                "virtual_cues": cues[j],
            }
        )
    ref = h["encounters"]
    found = episodes(t[info], xy[info])
    ma = match(found, ref)
    pairs = Counter((x["i"], x["j"]) for x in found)
    for k, e in enumerate(found):
        src = next((r for r, v in ma.items() if v == k), None)
        tables["episodes"].append(
            dict(
                run=name,
                **e,
                log_index=src,
                logged_s=ref[src]["time_s"] if src is not None else None,
                timing_difference_s=e["time_s"] - ref[src]["time_s"]
                if src is not None
                else None,
            )
        )
    for k, e in enumerate(ref):
        if k not in ma:
            tables["misses"].append(dict(run=name, log_index=k, **e))
    for radius in [0.44, 0.46, 0.48]:
        z = episodes(t[info], xy[info], radius)
        for tol in [0.25, 0.5, 1.0]:
            tables["sensitivity"].append(
                {
                    "run": name,
                    "radius_m": radius,
                    "tolerance_s": tol,
                    "video": len(z),
                    "log": len(ref),
                    "matches": len(match(z, ref, tol)),
                }
            )
    gates = []
    for e in h["tour_contacts"]:
        i, j = e["i"], e["j"]
        dist = norm(xy[:, i] - xy[:, j])
        near = np.argmin(abs(t - e["time_s"]))
        cued = any(
            v["sender"] == i
            and v["receiver"] == j
            and v["epoch"] == e["epoch"]
            and abs(v["time_s"] - e["time_s"]) < 0.001
            for v in h["exchanges"]
        )
        win = window(t, e)
        gates.append(
            {
                "run": name,
                "stage": e["stage"],
                "epoch": e["epoch"],
                "i": i,
                "j": j,
                "log_s": e["time_s"],
                "at_event_m": dist[near],
                "logged_m": e["distance_m"],
                "abs_error_mm": abs(dist[near] - e["distance_m"]) * 1000,
                "duration_s": t[win][-1] - t[win][0],
                "max_m": dist[win].max(),
                "supports_dwell": dist[win].max() <= 0.46,
                "shifts_pass": all(
                    dist[window(t, e, shift)].max() <= 0.46
                    for shift in [-0.30, 0, 0.30]
                ),
                "logged_virtual_cue": cued,
            }
        )
    tables["visits"].extend(gates)
    for i, j in combinations(range(8), 2):
        tables["edges"].append(
            {
                "run": name,
                "i": i,
                "j": j,
                "video_episodes": pairs[i, j],
                "logged_visits": sum(v["i"] == i and v["j"] == j for v in gates),
                "logged_cues": sum(
                    v["i"] == i and v["j"] == j and v["logged_virtual_cue"]
                    for v in gates
                ),
            }
        )
    summary = {
        "run": name,
        "video_sha256": d["video_sha256"],
        "log_sha256": d["log_sha256"],
        "start_video_s": d["start"],
        "nominal_per_video_s": d["rate"],
        "frames": len(t),
        "glare_recoveries": d["recovered"].sum(),
        "max_step_px": norm(np.diff(d["raw"], axis=0)).max(),
        "min_assignment_margin_px": d["gap"].min(),
        "min_raw_separation_px": minima(t, d["raw"])["min_m"],
        "nearest_id_matches": sum(nearest == np.arange(8)),
        "endpoint_mm": stats(err * 1000),
        "heading_deg": stats(yaw),
        "min_pose": minima(t, xy),
        "min_chassis": minima(t, body),
        "min_information_pose": minima(t[info], xy[info]),
        "episode_count": len(found),
        "matched": len(ma),
        "log_episodes": len(ref),
        "proximity_by_receiver": [
            sum(v for (i, j), v in pairs.items() if i in (0, 1) and j == r)
            for r in range(2, 8)
        ],
        "cue_counts": [cues[j] for j in range(2, 8)],
        "dwell_pass": sum(int(e["supports_dwell"]) for e in gates),
        "cue_support": sum(
            int(e["supports_dwell"] and e["logged_virtual_cue"]) for e in gates
        ),
        "video_in_target_ids": (np.flatnonzero(miss[2:] <= 0.28) + 2).tolist(),
        "logged_arrival_ids": (np.flatnonzero(h["per_robot_arrived"][2:]) + 2).tolist(),
        "geometry_agreements": int(
            np.sum((miss[2:] <= 0.28) == (np.array(h["per_robot_error_m"][2:]) <= 0.28))
        ),
        "arrival_agreements": int(
            np.sum(((miss[2:] <= 0.28) & conf[2:]) == h["per_robot_arrived"][2:])
        ),
        "camera_weights": w.tolist(),
    }
    if partial:
        # Never report a pre-navigation pose as a deadline measurement.
        for key in ("nearest_id_matches", "endpoint_mm", "heading_deg",
                    "video_in_target_ids", "geometry_agreements", "arrival_agreements"):
            summary[key] = None
    return summary, xy


def compare_paths(data, tracks):
    rows = []
    for a, b in combinations(data, 2):
        # A timing-aware and timing-normalized comparison, limited to active tours.
        def edges(d):
            return np.array(
                [0] + [e["time_s"] for e in d["log"]["tour_waypoint_completions"]]
            )

        def interp(d, x):
            return np.array(
                [
                    [np.interp(x, d["t"], col) for col in z.T]
                    for z in tracks[d["run"]].transpose(1, 0, 2)
                ]
            ).transpose(2, 0, 1)

        ea, eb = edges(a), edges(b)
        if len(ea) != 37 or len(eb) != 37:
            raise ValueError("Incomplete station timing")
        u = np.arange(0, min(ea[-1], eb[-1]), 0.04)
        phase = np.linspace(0, 36, 3601)

        def align(e, grid=phase):
            return np.interp(grid, np.arange(37), e)

        for tag, ta, tb in [
            ("same_time", u, u),
            ("same_stage_fraction", align(ea), align(eb)),
        ]:
            dist = norm(interp(a, ta) - interp(b, tb)) * 1000
            for role, cols in [("beacons", slice(0, 2)), ("recipients", slice(2, 8))]:
                rows.append(
                    {
                        "run1": a["run"],
                        "run2": b["run"],
                        "alignment": tag,
                        "robots": role,
                        "median_mm": np.median(dist[:, cols]),
                        "p95_mm": np.percentile(dist[:, cols], 95),
                    }
                )
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("batch", type=Path)
    ap.add_argument("--cache", type=Path, default=Path("cache"))
    ap.add_argument("--seed", type=int, default=910001)
    ap.add_argument("--frozen", type=Path)
    ap.add_argument("--out", type=Path, default=Path("results"))
    args = ap.parse_args()
    if args.seed != 910001 and not args.frozen:
        ap.error("Supply the original frozen calibration for subsequent seeds.")
    out = args.out
    if (
        out.exists()
        and (out / "summary.json").exists()
        and json.loads((out / "summary.json").read_text())["seed"] != args.seed
    ):
        ap.error("Choose a new output folder for a new seed.")
    out.mkdir(parents=True, exist_ok=True)
    data = [
        dataset(p, args.cache)
        for p in sorted((args.batch / "returned").glob(f"tnc_v13_*_{args.seed}"))
    ]
    if len(data) != 4:
        raise ValueError("Incomplete four-condition block")
    checks = json.loads((args.batch / "publication_checksums.json").read_text())
    for d in data:
        for f, k in [
            ("log.txt", "log_sha256"),
            ("robotarium_video.mp4", "video_sha256"),
        ]:
            if checks["returned/" + d["run"] + "/" + f] != d[k]:
                raise ValueError("Input checksum mismatch")
    if args.frozen:
        if args.seed == 910001:
            ap.error("Use leave-one-run-out for the development seed.")
        frozen = json.loads(args.frozen.read_text())
    else:
        frozen = {
            "training_runs": [d["run"] for d in data],
            "weights": fit(data).tolist(),
            "baseline": fit(data, False).tolist(),
        }
    save(out / "calibration.json", frozen)
    tables = {
        k: []
        for k in ["endpoints", "episodes", "misses", "sensitivity", "visits", "edges"]
    }
    tracks = {}
    runs = []
    for i, d in enumerate(data):
        other = data[:i] + data[i + 1 :]
        w = np.array(frozen["weights"]) if args.frozen else fit(other)
        base = np.array(frozen["baseline"]) if args.frozen else fit(other, False)
        r, z = analyze(d, w, base, out, tables)
        runs.append(r)
        tracks[d["run"]] = z
    tables["path_comparisons"] = compare_paths(data, tracks)
    for name, rows in tables.items():
        if rows:
            table(out / (name + ".csv"), rows)
        elif name == "misses":
            (out / "misses.csv").write_text(
                "run,log_index,i,j,start_s,time_s,distance_m\n"
            )

    def col(t, k):
        return [x[k] for x in tables[t]]

    dt = [x for x in col("episodes", "timing_difference_s") if x is not None]
    summary = {
        "seed": args.seed,
        "mode": "frozen" if args.frozen else "leave_one_recording_out_development",
        "endpoint_mm": stats(col("endpoints", "error_mm")),
        "baseline_mm": stats(col("endpoints", "uncorrected_error_mm")),
        "heading_deg": stats(col("endpoints", "heading_error_deg")),
        "abs_timing_s": stats(np.abs(dt)) if dt else None,
        "timing_bias_s": np.median(dt) if dt else None,
        "distance_mm": stats(col("visits", "abs_error_mm")),
        "supported_dwells": sum(col("visits", "supports_dwell")),
        "supported_with_shifts": sum(col("visits", "shifts_pass")),
        "max_dwell_m": max(col("visits", "max_m")),
        "runs": runs,
    }
    save(out / "summary.json", summary)
    print(
        json.dumps(
            {k: v for k, v in summary.items() if k != "runs"},
            default=lambda x: x.item(),
            indent=2,
        )
    )
    for r in runs:
        print(
            r["run"],
            r["matched"],
            r["dwell_pass"],
            r["video_in_target_ids"],
            r["logged_arrival_ids"],
        )


if __name__ == "__main__":
    main()
