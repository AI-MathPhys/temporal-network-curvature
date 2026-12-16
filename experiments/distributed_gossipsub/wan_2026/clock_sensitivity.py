"""Offline timestamp sensitivity for the seven excluded DigitalOcean diagnostics."""
import csv
import json
from pathlib import Path
import statistics
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / "source"))
from experiments.distributed_gossipsub.digitalocean import controller as ctl

out = base / "do-diagnostic-261212"
spec = json.loads((out / "design.json").read_text())
deadline = spec["config"]["deadline_ms"] * 1_000_000
window = spec["config"]["validator_window_ms"] * 1_000_000
results = []
for row in spec["diagnostic_rows"]:
    folder = out / ("diagnostic_" + row["run_id"])
    sums = json.loads((folder / "checksums.json").read_text())
    assert all(ctl.digest((folder / filename).read_bytes()) == sha for filename, sha in sums.items())
    summary = ctl.summarize(folder, spec["config"])
    assert summary == json.loads((folder / "summary.json").read_text())
    assert summary["mode"] == "clock_diagnostic_only" and not summary["quality_ok"]
    delivered = {}
    offers = []
    for slot, peer in ctl.records(folder):
        for e in peer["events"] or []:
            cross = slot != e["Pub"] % 2
            if e["Kind"] == "delivery" and e["Pub"] != peer["peer"]:
                delivered.setdefault((peer["peer"],e["ID"]), (e["At"]-e["Sent"], cross))
            if e["Kind"] in {"accept", "reject"} and cross:
                assert e["Window"] == e["At"] // window
                offers.append(e["At"] % window)
    assert len(delivered) == summary["unique"]
    cross_times = [t for t, cross in delivered.values() if cross]
    assert len(cross_times) == summary["cross_site"]
    for ms in (0, 1, 6, 8, 10):
        b = ms * 1_000_000
        sure = sum(t + cross*b <= deadline for t,cross in delivered.values())
        possible = sum(t - cross*b <= deadline for t,cross in delivered.values())
        den = summary["eligible"]
        results.append(dict(run=folder.name, schedule=row["schedule"], peers=row["n_nodes"],
            pairwise_assumption_ms=ms, expected_pairs=den, received=len(delivered),
            cross_received=len(cross_times), median_cross_ms=round(statistics.median(cross_times)/1e6,3),
            certainly_on_time=sure, possibly_on_time=possible, ambiguous=possible-sure,
            lower_pct=round(100*sure/den,4), upper_pct=round(100*possible/den,4),
            cross_offers=len(offers), cross_offers_near_edge=sum(t<b or t+b>=window for t in offers),
            diagnostic_only=True))
with (out/"clock-sensitivity.csv").open("w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=results[0])
    w.writeheader()
    w.writerows(results)
for r in results:
    if r["pairwise_assumption_ms"] in (6,8,10):
        print(r["run"].removeprefix("diagnostic_primary_"), r["pairwise_assumption_ms"],
              r["median_cross_ms"], r["lower_pct"], r["upper_pct"], r["ambiguous"],
              r["cross_offers_near_edge"], r["cross_offers"])
