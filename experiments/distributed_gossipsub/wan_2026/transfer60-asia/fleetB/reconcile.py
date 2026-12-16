"""Reconcile raw records by deployment, no pooling. Run only when collection is closed."""
from audit import *
import hashlib
work=base.parent
b=work/'fleetB'
def report(deployments):
    c.previous()
    check(read(b/"teardown.json")["verified_empty"] and (b/"phase-lock.sha256").read_text().strip()==LOCK,"fleet B close")
    p=b/'measurements'/rows[182]['run_id']
    try:
        s.controller.clock_envelope(read(p/'manifest.json'),read(p/'post.json'))
    except ValueError as e:
        check(str(e)=="clock series did not cover publication","different problem")
    else:raise ValueError("clock failure not reproduced")
    dropped={rows[i-1]["block_id"] for i in [80,183,250]}
    results=dict(status="Separate deployment analyses after interruptions. No pooling.",phase_sha256=LOCK,interruptions={"80":"controller standby, no logs","183":"three clock series started late","250":"one clock series started late"},excluded_blocks=sorted(dropped),fleets={})
    trials={}
    for label,folder,selection,n in deployments:
        check(read(folder/"teardown.json")["verified_empty"],"cleanup verification")
        check((folder/"phase-lock.sha256").read_text().strip()==LOCK,"phase lock")
        data,progress=replay(folder,selection)
        stats=summarize_fleet([(r,z) for r,z in data if r["block_id"] not in dropped],n)
        stats.update(cleanup=read(folder/"teardown.json"),verified=len(data),qc_pass=sum(z["quality_ok"] for _,z in data),max_clock_ms=max(x["clock_ms"] for x in progress),max_host_p95_ms=max(x["worst_p95_ms"] for x in progress))
        results["fleets"][label]=stats
        for (r,z),q in zip(data,progress):
            flag="included" if r["stage"]=="F4" else r["stage"]
            if r["block_id"] in dropped:flag="interrupted block"
            if r["block_id"] in stats["failed_arms"]:flag="failed block"
            check(r["order"] not in trials,"duplicate trial")
            trials[r["order"]]=dict(fleet=label,order=r["order"],id=r["run_id"],block=r["block_id"],schedule=r["schedule"],analysis=flag,pass_qc=q["pass_qc"],clock_ms=q["clock_ms"],worst_host_p95_ms=q["worst_p95_ms"],on_time=z["counts"]["on_time"] if flag=="included" else "",eligible=101600 if flag=="included" else "",checksums_sha256=sha(folder/"measurements"/r["run_id"]/"checksums.json"))
    for r in rows:
        k=r["order"]
        if k in trials:continue
        check(k in (80,183,250,251,252),"unaccounted gap")
        label={80:"A",183:"B",250:"C"}.get(k,"")
        flag={80:"interrupted - manifest only",183:"clock coverage failure",250:"clock coverage failure"}.get(k,"unattempted")
        trials[k]=dict(fleet=label,order=k,id=r["run_id"],block=r["block_id"],schedule=r["schedule"],analysis=flag)
    dest=work/"verified"
    dest.mkdir(exist_ok=True)
    with (dest/"trials-audit.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(trials[1]))
        writer.writeheader()
        writer.writerows(trials[i] for i in range(1,253))
    (dest/"results.json").write_text(json.dumps(results,indent=2,allow_nan=False))
    for label,stats in results["fleets"].items():
        print(label,{k:v for k,v in stats.items() if k not in ("comparisons","geography_descriptive")})
        for x in stats["comparisons"]:print({k:v for k,v in x.items() if k!="paired_counts"})

if __name__=="__main__":
    jobs=[("A",a,rows[:79],16),("B",b,rows[80:182],25)]
    if sys.argv[1:]==["ABC"]:
        last=work/'fleetC'
        check((last/"revoked").is_file(),"access not revoked")
        p=last/"measurements"/rows[249]["run_id"]
        try:
            s.controller.clock_envelope(read(p/"manifest.json"),read(p/"post.json"))
        except ValueError as e:
            check(str(e)=="clock series did not cover publication","different failure")
        else:raise ValueError("clock failure not reproduced")
        for f in (a,b,last):
            check(not any((f/"measurements"/r["run_id"]).exists() for r in rows[250:]),"unexpected attempt")
        jobs.append(("C",last,rows[183:249],16))
    else:
        check(sys.argv[1:]==["AB"] and not (work/'fleetC'/'started.json').exists(),"explicit close required")
    report(jobs)
