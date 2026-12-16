"""Audit the timing pilot without modifying the formal study or its prediction lock."""
from collections import defaultdict
from statistics import mean
import math
from shift_pilot import audit, csv, ctl, digest, json, plan, root


def save(name, rows):
    if not rows:
        return
    with (root / name).open("w", newline="") as f:
        table = csv.DictWriter(f, fieldnames=list(rows[0]))
        table.writeheader()
        table.writerows(rows)


def percentile(seq, p):
    return sorted(seq)[math.ceil(len(seq)*p)-1]


def audit_run(row):
    folder = root / row["run"]
    read = lambda name: json.loads((folder / name).read_text())
    m = read("manifest.json")
    post = read("post.json")
    events = m["start"]["Schedule"]
    summary = read("summary.json")
    arrivals = {}
    errors = [[], []]
    for slot, rec in ctl.records(folder):
        for e in rec["events"] or []:
            i = e["ID"] - 1
            if e["Kind"] == "attempt":
                errors[slot].append(abs(e["Sent"] - events[i][0])/1e6)
            if e["Kind"] in ("accept", "reject"):
                assert e["Window"] == e["At"] // 50000000
            if e["Kind"] == "delivery" and e["Pub"] != rec["peer"]:
                # Reconstruct both absolute timestamps independently with the injected shift.
                sent = e["Sent"] + (e["Pub"] % 2)*row["shift_ms"]*1000000
                recv = e["At"] + slot*row["shift_ms"]*1000000
                uncertainty = 8000000 if slot != e["Pub"]%2 else 0
                arrivals.setdefault((rec["peer"], i), (recv-sent, uncertainty))
    assert len(arrivals)==row["unique"]
    assert sum(t+b<=140000000 for t,b in arrivals.values()) == summary["counts"]["certain"]
    assert sum(t-b<=140000000 for t,b in arrivals.values()) == summary["counts"]["possible"]
    data=[]
    for slot, resource in enumerate(read("resources.json")):
        assert len(errors[slot])==400
        pre, after = resource["before"], resource["after"]
        cpu = [int(x)-int(y) for x,y in zip(after["cpu"].split()[1:9],pre["cpu"].split()[1:9],strict=True)]
        samples=post["samples"][slot]
        bounds = [ctl.check_clock(c) for c in [m["clocks_before"][slot],*samples[1::2],post["clocks_after"][slot]]]
        sample_times = [(int(t) - m["start"]["T0"] - m["epoch_offsets_ns"][slot])/1e9 for t in samples[::2]]
        data.append(dict(run=row["run"],site=("sfo3","nyc3")[slot],measurements=len(bounds),
                         max_clock_ms=max(bounds),first_sample_s=min(sample_times),last_sample_s=max(sample_times),
                         phase_median_ms=percentile(errors[slot],0.5),phase_p95_ms=percentile(errors[slot],0.95),
                         busy_pct=100*(sum(cpu)-cpu[3]-cpu[4]-cpu[7])/sum(cpu),
                         steal_pct=100*cpu[7]/sum(cpu),peak_mib=int(after["VmHWM:"].split()[1])/1024,
                         private_tx_bytes=int(after["eth1:"].split()[9])-int(pre["eth1:"].split()[9])))
    return data


def analyze():
    spec = json.loads((root/"design.json").read_text())
    assert spec == plan()
    allrows = audit(spec)
    assert len(allrows)==57
    data = [d for r in allrows for d in audit_run(r)]
    save("hosts.csv",data)
    for site in ("sfo3","nyc3"):
        ds=[d for d in data if d["site"]==site]
        print(site, {key: round(max(d[key] for d in ds),4) for key in
                   ("max_clock_ms","phase_p95_ms","busy_pct","steal_pct","peak_mib")})
    print("Private tx GiB",sum(d["private_tx_bytes"] for d in data)/2**30)
    by_cell=defaultdict(list)
    for r in allrows:
        by_cell[r["peers"],r["cap"],r["schedule"],r["shift_ms"]].append(r)
    cells=[]
    for (n,k,s,h),group in sorted(by_cell.items()):
        assert {r["rep"] for r in group}=={0,1,2} and len(group)==3
        passing=[r for r in group if r["passed"]]
        cells.append(dict(peers=n,capacity=k,schedule=s,shift_ms=h,passed=len(passing),total=len(group),
                          mean_delivery_pct=mean(r["delivery_pct"] for r in group),
                          mean_low_pct=mean(r["low_pct"] for r in passing) if passing else "",
                          mean_high_pct=mean(r["high_pct"] for r in passing) if passing else ""))
    save("cells.csv",cells)
    contrasts=[]
    for rep in range(3):
        block = {(r["schedule"],r["shift_ms"]):r for r in allrows
                 if r["peers"]==32 and r["cap"]==2 and r["rep"]==rep
                 and r["schedule"] in ("staggered","synchronized")}
        assert len(block)==6
        complete=all(r["passed"] for r in block.values())
        for h in (-8,0,8):
            a,b=block["staggered",h],block["synchronized",h]
            contrasts.append(dict(rep=rep,shift_ms=h,all_six_pass=complete,
                staggered_minus_synchronized_low_pp=a["low_pct"]-b["high_pct"] if complete else "",
                staggered_minus_synchronized_high_pp=a["high_pct"]-b["low_pct"] if complete else ""))
    save("contrasts.csv",contrasts)
    print("Complete shift blocks",sum(x["all_six_pass"] for x in contrasts)//3)
    print("Clock range",min(r["clock_ms"] for r in allrows),max(r["clock_ms"] for r in allrows))
    print("Publication count",sum(r["published"] for r in allrows))
    print("Failed rows",[(r["run"],r["clock_ms"],r["p95_ms"]) for r in allrows if not r["passed"]])
    print("Verified design",digest((root/"design.json").read_bytes()))


if __name__=="__main__":
    analyze()
