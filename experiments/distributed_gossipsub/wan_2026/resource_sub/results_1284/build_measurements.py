"""Rebuild numeric measurements from the operator's decrypted archives (optional)."""
import csv
import gzip
import hashlib
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
# campaign, deployment, relative archive path, expected number of assignments
SOURCES = [
    ("A", "F0", "50734741893", 12),
    ("A", "F1", "50738060396/F1", 192),
    ("A", "F2", "50859282154/F2", 192),
    ("A", "F3a", "50859282154/F3", 128),
    ("A", "F3b", "50922875082/F3", 64),
    ("B", "F0", "50939271869/F0", 24),
    ("B", "F1", "50946524951/F1", 224),
    ("B", "F2a", "50982018387/F2", 96),
    ("B", "F2b", "51002705325/F2", 128),
    ("B", "F3", "51029233177/F3", 224),
]
MISS = -2**63

def read(p):
    return json.loads(p.read_bytes())

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(name, rows):
    with (HERE / name).open("w", encoding="utf8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

def extract(item):
    root, (campaign, label, source, n) = item
    key = campaign + "_" + label
    path = root / source / "live"
    lock = read(path / "lock.json")
    end = read(path / "cleanup.json")
    assert end["verified_empty"] and end["prefix"] == lock["prefix"]
    assert lock["regions"][:3] == ["sfo2", "nyc1", "lon1"]
    dirs = sorted(path.glob("*/manifest.json"), key=lambda p: read(p)["start"]["T0"])
    assert len(dirs) == n
    latency = np.full((n,800,32), MISS, dtype="<i8")
    targets = np.full((n,800), MISS, dtype="<i8")
    sent = targets.copy()
    publisher = np.zeros((n,800), dtype="u1")
    slots = np.zeros((n,32), dtype="u1")
    rows, hosts = [], []
    for j, file in enumerate(dirs):
        folder = file.parent
        m = read(file)
        r = m["trial"]
        assert r["run_id"] == folder.name and m["worker"] == lock["binary"]
        assert m.get("epoch_offsets_ns",[0]*4) == [0]*4
        checks = read(folder/"checksums.json")
        for name, expected in checks.items():
            assert Path(name).name == name and sha(folder/name) == expected
        s = read(folder/"summary.json")
        counts = s["counts"]
        assert len(m["start"]["Schedule"]) == s["scheduled"] == counts["published"] == 800
        publisher[j] = [p for _,p in m["start"]["Schedule"]]
        if r.get("slots"):
            slots[j] = r["slots"]
        received = []
        for i in range(4):
            name = f"{i}.jsonl.gz"
            assert name in checks
            with gzip.open(folder/name,"rb") as z:
                for line in z:
                    x = json.loads(line)
                    peer = x["peer"]
                    assert peer % 4 == i
                    for msg, target in x["targets"].items():
                        targets[j,int(msg)-1] = target
                    for e in x["events"] or []:
                        k = e["ID"]-1
                        if e["Kind"] == "attempt":
                            assert peer == publisher[j,k]
                            sent[j,k] = e["Sent"]
                        elif e["Kind"] == "delivery":
                            assert e["Pub"] != peer and e["Peer"] == peer
                            received.append((k,peer,e["At"],e["Sent"]))
        assert np.all(targets[j] != MISS) and np.all(sent[j] != MISS)
        for k,peer,at,t0 in received:
            assert t0 == sent[j,k] and latency[j,k,peer] == MISS
            latency[j,k,peer] = at - t0
        y = latency[j]
        seen = y != MISS
        delta = (publisher[j,:,None]%4 != np.arange(32)%4)*8000000
        assert seen.sum() == s["unique"] == len(received)
        for name, deadline in [("on_time",140000000),("certain",140000000-delta),("possible",140000000+delta)]:
            assert (seen & (y <= deadline)).sum() == counts.get(name,0)
        pilot = label == "F0"
        split = (key in ("A_F3a","A_F3b") and r["block"] == 6) or (
                 key in ("B_F2a","B_F2b") and r["block"] == 4)
        status = "calibration" if pilot else "split_block" if split else "matched"
        row = dict(campaign=campaign, deployment=label, trial=folder.name, array_index=j,
            block=r["block"], topology_seed=r["topology_seed"], arm=r["arm"], policy=r["schedule"],
            slots=int(slots[j].sum()) or "", jobs_s=r.get("rate",""), quality=s["quality_ok"],
            analysis=status, eligible=24800, published=counts["published"], received=len(received),
            timely=counts["on_time"], certain=counts["certain"], possible=counts["possible"],
            timely_pct=s["deadline_reach"]*100, max_clock_ms=s["max_clock_ms"],
            max_host_p95_ms=max(h["p95_ms"] for h in s["host_stats"]), mesh_connected=s["mesh_connected"],
            phase_median_ms=s["phase_median_ms"], phase_p95_ms=s["phase_p95_ms"], max_drift_ns=s["max_drift_ns"])
        for name in ("accept","reject","drops","duplicates","negative","clock_violation","rpc_received",
                     "rpc_sent","carry","unfinished","queue_wait_ns","pulses","fresh","backlogged","target_collisions"):
            row[name] = counts.get(name,0)
        row["source_checksums_sha256"] = sha(folder/"checksums.json")
        rows.append(row)
        for h in s["host_stats"]:
            hosts.append(dict(trial=folder.name, site=lock["regions"][h["slot"]], slot=h["slot"],
                              median_ms=h["median_ms"],p95_ms=h["p95_ms"]))
    np.savez_compressed(HERE/"measurements"/(key+".npz"), latency_ns=latency, target_ns=targets,
                        sent_ns=sent, publisher=publisher, slots=slots)
    meta = dict(campaign=campaign, deployment=label, github_run=source.split("/")[0],
                revision=lock["commit"],sites=" ".join(lock["regions"]),trials=n,quality_passes=sum(r["quality"] for r in rows),
                matched=sum(r["analysis"]=="matched" for r in rows),machine=lock["machine"],
                hours=(end["finished"]-lock["created"])/3600, verified_empty=end["verified_empty"],
                plan=lock["plan"],worker=lock["binary"])
    print(key,n,"verified",flush=True)
    return rows,hosts,meta

if __name__=="__main__":
    root=Path(sys.argv[1])
    (HERE/"measurements").mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=4) as pool:
        groups=list(pool.map(extract,[(root,item) for item in SOURCES]))
    rows=[r for g in groups for r in g[0]]
    assert len({r["trial"] for r in rows})==len(rows)==1284
    assert sum(r["quality"] for r in rows)==1283
    assert sum(r["analysis"]=="matched" for r in rows)==1196
    save("trials.csv",rows)
    save("host_timing.csv",[h for g in groups for h in g[1]])
    save("deployments.csv",[g[2] for g in groups])
