"""Reconstruct summaries and verify diagnostics without exporting network addresses."""
import csv
from pilot_pair import base, ctl, json, digest

out = base / "do-diagnostic-261212"
spec = json.loads((out / "design.json").read_text())
rows = []
for r in spec["diagnostic_rows"]:
    path = out / ("diagnostic_" + r["run_id"])
    if not (path / "checksums.json").exists():
        continue
    checks = json.loads((path / "checksums.json").read_text())
    assert {"0.jsonl.gz", "1.jsonl.gz", "resources.json", "manifest.json", "summary.json", "post.json"} <= checks.keys()
    assert all(digest((path / f).read_bytes()) == sha for f, sha in checks.items())
    m = json.loads((path / "manifest.json").read_text())
    assert m["worker"] == spec["worker"] and m["mode"] == "clock_diagnostic_only"
    assert m["trial"] == dict(r, run_id=path.name, execution_mode=m["mode"], status="excluded_from_calibration")
    s = ctl.summarize(path, spec["config"])
    assert s == json.loads((path / "summary.json").read_text()) and not s["quality_ok"]
    resources = json.loads((path / "resources.json").read_text())
    tx = 0
    cpu, steal, mem = [], [], []
    for sample in resources:
        b, a = sample["before"], sample["after"]
        tx += int(a["eth1:"].split()[9]) - int(b["eth1:"].split()[9])
        ticks = [int(i) - int(j) for i,j in zip(a["cpu"].split()[1:9],b["cpu"].split()[1:9],strict=True)]
        cpu.append(100 * (1 - (ticks[3]+ticks[4]+ticks[7])/sum(ticks)))
        steal.append(100 * ticks[7]/sum(ticks))
        mem.append(int(a["VmHWM:"].split()[1])/1024)
    row = dict(run=path.name, peers=s["peers"], schedule=r["schedule"], cap=r["val_cap"],
               connected=s["mesh_connected"], published=s["counts"]["published"],
               failed=s["counts"]["failed"], trace_drops=s["counts"]["drops"],
               unique_received=s["unique"], possible=s["eligible"],
               reach_pct=round(100*s["unique"]/s["eligible"],3), cross_received=s["cross_site"],
               cross_possible=s["scheduled"]*s["peers"]//2, median_ms=s["phase_median_ms"],
               p95_ms=s["phase_p95_ms"], max_drift_ms=s["max_drift_ns"]/1e6,
               clock_before_ms=round(s["clock_bound_ms"][0],6),
               clock_after_ms=round(s["clock_bound_ms"][1],6),
               private_tx_bytes=tx, max_cpu_pct=round(max(cpu),2), max_steal_pct=round(max(steal),2),
               max_process_MiB=round(max(mem),2), calibration_eligible=False)
    rows.append(row)
    print(row["run"],row["unique_received"],row["cross_received"],row["p95_ms"],row["clock_before_ms"],row["clock_after_ms"])
if rows:
    with (out / "diagnostics.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f,fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    print("Verified",len(rows),"diagnostics. Total private TX within measurement snapshots (MiB):",
          round(sum(r["private_tx_bytes"] for r in rows)/2**20,2))
