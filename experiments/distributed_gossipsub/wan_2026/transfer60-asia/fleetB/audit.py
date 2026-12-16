import continuation as c
from continuation import s,check,sha,read,base,first,second,a,LOCK
import json,sys,csv,statistics
from pathlib import Path
cfg, rows=s.design()
def replay(folder,selection):
    root=folder/"measurements"
    meta=read(root/"campaign.json")
    check(meta==dict(s.metadata(cfg,rows),inventory_sha=meta["inventory_sha"],hosts_sha=meta["hosts_sha"]),"design changed")
    phases=read(c.pred)["fit"]["phases"]
    progress=[json.loads(x) for x in (folder/"progress.jsonl").read_text().splitlines()]
    check(len(progress)==len(selection),"wrong number of trials")
    data=[]
    for r,l in zip(selection,progress):
        z=s.verify(root,r,cfg,meta,phases,True)
        check((r["order"],r["run_id"],z["quality_ok"],z["max_clock_ms"])==(l["order"],l["trial"],l["pass_qc"],l["clock_ms"]),"telemetry discrepancy")
        check(z["counts"]["published"]==800 and z["mesh_connected"] and not any(z["counts"].get(k,0) for k in ["drops","clock_violation","failed"]),"integrity")
        data.append((r,z))
    print(len(data),"trials verified, including all 8 raw logs each",flush=True)
    return data,progress

if __name__=="__main__" and sys.argv[1:]==["check-a"]:
    c.previous()
    replay(a,rows[:79])
def summarize_fleet(data,n):
    blocks={}
    for r,z in data:
        if r["stage"]=="F4":
            b=blocks.setdefault(r["block_id"],{})
            check(r["schedule"] not in b,"duplicate")
            b[r["schedule"]]=z
    check(len(blocks)==n and all(set(b)==set(s.ARMS) for b in blocks.values()),"assignment mismatch")
    excluded={k:[u for u,x in b.items() if not x["quality_ok"]] for k,b in blocks.items() if any(not x["quality_ok"] for x in b.values())}
    strict={k:b for k,b in blocks.items() if k not in excluded}
    result=dict(assigned_complete=n,failed_arms=excluded,strict_complete=len(strict),geography_descriptive=s.breakdown(strict),comparisons=[])
    if not strict:return result
    pairs=result["comparisons"]
    for ctrl in s.ARMS[:-1]:
        g=s.ARMS[-1]
        counts={k:b[g]["counts"]["on_time"]-b[ctrl]["counts"]["on_time"] for k,b in strict.items()}
        d=list(counts.values())
        means={u:statistics.mean(b[u]["counts"]["on_time"] for b in strict.values())/1016 for u in [ctrl,g]}
        for u,v in means.items():
            check(abs(v-result["geography_descriptive"]["all_routes"][u]["by140_pct"])<1e-9,"endpoint disagreement")
        pairs.append(dict(control=ctrl,guided_pct=means[g],control_pct=means[ctrl],wins=sum(x>0 for x in d),ties=d.count(0),
            mean_gain_pp=statistics.mean(d)/1016,bootstrap95_pp=s.interval([x/1016 for x in d]),p=s.exact(d),paired_counts=counts,
            clock_pp=[100*statistics.mean(b[g]["deadline_interval"][j]-b[ctrl]["deadline_interval"][1-j] for b in strict.values()) for j in (0,1)]))
    adjusted=0
    for i,x in enumerate(sorted(pairs,key=lambda y:y["p"])):
        adjusted=max(adjusted,min(1,(3-i)*x["p"]))
        x["holm_p"]=adjusted
    return result

def finish():
    check((base/"collected").is_file() and read(base/"teardown.json")["verified_empty"],"collection/cleanup incomplete")
    check((base/"phase-lock.sha256").read_text().strip()==LOCK and read(second/"continuation.json")["training_fleet"]==sha(first/"campaign.json"),"continuation record")
    c.previous()
    results=dict(status="Interrupted at order 80. Separate deployments. No replacement, no pooling.",phase_sha256=LOCK,interrupted_order=80,excluded_block=rows[79]["block_id"],fleets={})
    trials=[]
    for label,folder,selection,n in [("A",a,rows[:79],16),("B",base,rows[80:],43)]:
        data,progress=replay(folder,selection)
        stats=summarize_fleet([(r,z) for r,z in data if r["block_id"]!=rows[79]["block_id"]],n)
        stats.update(cleanup=read(folder/"teardown.json"),verified=len(data),qc_pass=sum(z["quality_ok"] for _,z in data),max_clock_ms=max(x["clock_ms"] for x in progress),max_host_p95_ms=max(x["worst_p95_ms"] for x in progress))
        results["fleets"][label]=stats
        for (r,z),p in zip(data,progress):
            flag="included" if r["stage"]=="F4" else r["stage"]
            if r["block_id"]==rows[79]["block_id"]:flag="interrupted block"
            if r["block_id"] in stats["failed_arms"]:flag="failed block"
            trials.append(dict(fleet=label,order=r["order"],id=r["run_id"],block=r["block_id"],schedule=r["schedule"],analysis=flag,pass_qc=p["pass_qc"],clock_ms=p["clock_ms"],worst_host_p95_ms=p["worst_p95_ms"],on_time=z["counts"]["on_time"] if flag=="included" else "",eligible=101600 if flag=="included" else "",checksums_sha256=sha(folder/"measurements"/r["run_id"]/"checksums.json")))
        print(label,{k:v for k,v in stats.items() if k not in ("comparisons","geography_descriptive")})
        for x in stats["comparisons"]:print({k:v for k,v in x.items() if k!="paired_counts"})
    trials.insert(79,dict(fleet="A",order=80,id=rows[79]["run_id"],block=rows[79]["block_id"],schedule=rows[79]["schedule"],analysis="interrupted - manifest only"))
    check([x["order"] for x in trials]==list(range(1,253)),"assignment reconciliation")
    with (base/"trials-audit.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(trials[0]))
        writer.writeheader()
        writer.writerows(trials)
    (base/"results.json").write_text(json.dumps(results,indent=2,allow_nan=False))

if __name__=="__main__" and sys.argv[1:]==["finish"]:
    finish()
