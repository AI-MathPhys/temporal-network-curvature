"""Post-hoc endpoint checks for the Singapore transfer. Run after report.py.

python -m results_1284.campaign_588.singapore.endpoints F2/live F3a/live F3b/live analysis
"""
import csv
from pathlib import Path
import sys
from collections import Counter
from itertools import product

from core.controller import records
from freeze import read
from results_1284.campaign_588.singapore.report import save


def endpoints(path, row, regions):
    m = read(path / "manifest.json")
    assert m.get("epoch_offsets_ns", [0]*4) == [0]*4
    schedule = m["start"]["Schedule"]
    counts = {(i, j): Counter() for i, j in product(range(4), repeat=2)}
    for _, source in schedule:
        for peer in range(32):
            if peer != source:
                counts[source % 4, peer % 4]["eligible"] += 1
    for slot, rec in records(path):
        for event in rec["events"] or []:
            if event["Kind"] != "delivery" or event["Pub"] == event["Peer"]:
                continue
            origin = event["Pub"] % 4
            cell = counts[origin, slot]
            dt = event["At"] - event["Sent"]
            error = 8000000 if slot != origin else 0
            cell["received"] += 1
            cell["timely"] += int(dt <= 140000000)
            cell["certain"] += int(dt + error <= 140000000)
            cell["possible"] += int(dt - error <= 140000000)
    for k in ["eligible", "received", "timely"]:
        assert sum(v[k] for v in counts.values()) == int(row[k])
    for k, name in [("certain", "conservative"), ("possible", "optimistic")]:
        assert abs(100*sum(v[k] for v in counts.values())/24800 - float(row[name+"_pct"])) < 1e-8
    for (i,j), v in counts.items():
        assert v["eligible"] == (1400 if i == j else 1600)
        yield {
            **{k:row[k] for k in ("fleet", "run", "arm", "policy", "resource", "block", "included")},
            "source":regions[i], "recipient":regions[j],
            "group":"local" if i==j else "SG_cross" if 3 in (i,j) else "other_cross",
            **{k:v[k] for k in ["eligible", "received", "timely", "certain", "possible"]},
        }


def main(first, second, third, dest):
    rows = list(csv.DictReader((dest/"trials.csv").open(encoding="utf8")))
    assert len(rows) == 384
    full = []
    for f, root in [("F2",first),("F3a",second),("F3b",third)]:
        regions = read(root/"lock.json")["regions"]
        assert regions == ["sfo2","nyc1","lon1","sgp1"]
        for row in rows:
            if row["fleet"] == f:
                full.extend(endpoints(root/row["run"],row,regions))
        print("Reconciled",f,flush=True)
    assert len(full) == 6144
    save(dest/"endpoints.csv",full)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
