"""Pool source-linked tracks. Comparisons at the deadline use complete recordings only."""
import csv
import json
from pathlib import Path

import numpy as np

from analyze import save, stats, table
from detect import sha

ROOT = Path(__file__).resolve().parent


def read(path):
    with path.open(newline="", encoding="utf8") as f:
        return list(csv.DictReader(f))


def trace(out, name):
    directory = ROOT / "results" if name.endswith("910001") else out / "tracks"
    return directory / (name + ".npz")


def paired_counts(scored):
    blocks = []
    for seed in range(910001, 910011):
        group = [r for r in scored if r["seed"] == seed and r["complete"]]
        if len(group) < 4:
            continue
        row = dict(seed=seed)
        for source in ("log", "video"):
            counts = {r["arm"]: r[source + "_arrivals"] for r in group}
            one = counts["RS"] - counts["PS"]
            three = counts["RU"] - counts["PU"]
            row.update({source + "_single": one, source + "_uncertain": three,
                        source + "_interaction": one-three})
        blocks.append(row)
    return blocks


def report(out):
    runs = json.loads((out / "run_details.json").read_text())
    sources = {r["run"]: r for r in read(ROOT / "cohort/sources.csv")}
    assert len(runs) == len(sources) == len({r["run"] for r in runs}) == 40
    endpoints = read(out / "endpoints.csv")
    sensitivity = read(out / "sensitivity.csv")
    visits = read(out / "visits.csv")
    episodes = read(out / "episodes.csv")
    paths = read(out / "path_comparisons.csv")
    scores, flags, delays = [], [], []
    for r in runs:
        name = r["run"]
        short = r.get("partial", False)
        src = sources[name]
        assert src["video_sha256"] == r["video_sha256"] and src["log_sha256"] == r["log_sha256"]
        assert sha(trace(out, name)) == r["trace_sha256"]
        with np.load(trace(out, name)) as z:
            xy, t = z["xy_m"], z["nominal_s"]
            body = z["chassis_m"]
            assert np.isfinite(xy).all() and (np.diff(z["frame"]) == 1).all()
            assert 0 <= t[0] < .04 and (t[-1] >= 359.95) == (not short)
            info = z["information_phase"]
            assert np.array_equal(info, t < 300.003)
            # Net per-robot displacement avoids integrating pixel jitter.
            nav = None if short else np.linalg.norm(body[-1, 2:]-body[~info][0, 2:], axis=1)
        eps = [e for e in endpoints if e["run"] == name and int(e["robot"]) >= 2]
        assert len(eps) == (0 if short else 6)
        video = [int(e["robot"]) for e in eps if e["within_radius"] == e["log_confident"] == "True"]
        for e in eps:
            if (int(e["robot"]) in video) != (e["log_arrived"] == "True"):
                flags.append(e)
        if not short and "layout_s" in r:
            delays.append(r["start_video_s"] - r["layout_s"])
        m05, = [int(e["matches"]) for e in sensitivity if e["run"] == name and
                 float(e["radius_m"]) == .46 and float(e["tolerance_s"]) == .5]
        scores.append(dict(run=name, seed=int(name[-6:]), arm=name.split("_")[2].upper(),
            complete=not short, recording_s=src["seconds"], frames=r["frames"],
            nominal_end_s=r["final_nominal_s"], start_video_s=r["start_video_s"],
            timing="layout estimate" if short else "navigation onset",
            episodes=r["episode_count"], matched_1s=r["matched"], matched_05s=m05,
            dwells=r["dwell_pass"], cued_dwells=r["cue_support"],
            log_arrivals=len(r["logged_arrival_ids"]), video_arrivals=None if short else len(video),
            agreements=r["arrival_agreements"], nearest_ids=r["nearest_id_matches"],
            median_error_mm=None if short else r["endpoint_mm"]["median"],
            mean_recipient_displacement_m=None if short else nav.mean(),
            min_center_m=r["min_chassis"]["min_m"], min_reference_m=r["min_pose"]["min_m"],
            fallback_detections=r["glare_recoveries"], max_step_px=r["max_step_px"],
            min_spacing_px=r["min_raw_separation_px"], trace_sha256=r["trace_sha256"]))
    table(out / "runs.csv", scores)
    if flags:
        table(out / "disagreements.csv", flags)
    else:
        (out / "disagreements.csv").write_text(",".join(endpoints[0])+"\n")
    pairs = paired_counts(scores)
    table(out / "paired.csv", pairs)

    def data(items, key):
        return stats([float(r[key]) for r in items])

    def metrics(group):
        names = {s["run"] for s in group}
        e = [v for v in endpoints if v["run"] in names]
        recv = [v for v in e if int(v["robot"]) >= 2]
        v = [x for x in visits if x["run"] in names]
        ev = [abs(float(x["timing_difference_s"])) for x in episodes
              if x["run"] in names and x["timing_difference_s"]]
        return dict(recordings=len(group), endpoints_mm=data(e, "error_mm"),
                    uncorrected_mm=data(e, "uncorrected_error_mm"), yaw_deg=data(e, "heading_error_deg"),
                    nearest_id=sum(x["robot"] == x["nearest_log_id"] for x in e),
                    recipients=len(recv), geometry_agreements=sum((float(x["log_target_error_m"]) <= .28)
                       == (x["within_radius"] == "True") for x in recv),
                    arrival_agreements=sum(s["agreements"] for s in group),
                    video_arrivals=sum(s["video_arrivals"] for s in group),
                    log_arrivals=sum(s["log_arrivals"] for s in group),
                    logged_events=38*len(group), detected_events=sum(s["episodes"] for s in group),
                    matched_05s=sum(s["matched_05s"] for s in group),
                    matched_1s=sum(s["matched_1s"] for s in group),
                    timing_absolute_s=stats(ev), scheduled_visits=len(v),
                    dwell_support=sum(s["dwells"] for s in group),
                    cue_support=sum(s["cued_dwells"] for s in group),
                    visit_error_mm=data(v, "abs_error_mm"))

    complete = [s for s in scores if s["complete"]]
    summary = dict(
        all_recordings=len(runs), frames=sum(s["frames"] for s in scores),
        partial=[s["run"] for s in scores if not s["complete"]],
        development=metrics([s for s in complete if s["seed"] == 910001]),
        frozen_camera=metrics([s for s in complete if s["seed"] != 910001]),
        complete=metrics(complete),
        all_observed_tours=dict(episodes=len(episodes), matched_1s=sum(s["matched_1s"] for s in scores),
            matched_05s=sum(s["matched_05s"] for s in scores),
            supported_visits=sum(s["dwells"] for s in scores),
            shifted_visits=sum(x["shifts_pass"]=="True" for x in visits),
            supported_cues=sum(s["cued_dwells"] for s in scores)),
        partial_clock_proxy_error_s=stats(np.abs(np.asarray(delays)-3.667)),
        min_observed_center_m=min(r["min_center_m"] for r in scores),
        path_medians_mm={tag: {role:data([x for x in paths if x["alignment"] == tag and x["robots"] == role],
                           "median_mm") for role in ("beacons","recipients")}
                         for tag in ("same_time","same_stage_fraction")},
        matched_blocks=len(pairs),
        paired_pp={k:100*np.mean([x[k] for x in pairs])/6 for k in pairs[0] if k!="seed"})
    save(out / "summary.json", summary)
    print(json.dumps(summary["complete"], default=float, indent=2))


if __name__ == "__main__":
    report(ROOT / "cohort")
