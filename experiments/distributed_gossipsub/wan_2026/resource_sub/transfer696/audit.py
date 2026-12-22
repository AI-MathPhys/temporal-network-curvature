"""Verify encrypted-archive extracts and create paired summaries.

From resource_sub run python -m transfer696.audit DEST F0/live F1/live F2/live F3/live
"""
import csv
from pathlib import Path
import sys
import numpy as np
from freeze import read, deployment, verified
from core.design import digest,write
from .design import prepare, H, ROOT, WORKER, SITES, LEVELS, POLICY, SEED

def save(p,data):
    with p.open("x",encoding="utf8",newline="") as fh:
        w=csv.DictWriter(fh,fieldnames=data[0].keys())
        w.writeheader()
        w.writerows(data)

def audit(p,f):
    s=deployment(p)
    assert s["machine"]=="c-4" and s["regions"]==SITES and s["analysis_group"]=="SG696"
    h=digest((ROOT/"frozen.json").read_bytes()) if f else H
    assert s["fleet"]==f and s["plan"]==h and s["binary"]==WORKER
    assert s["commit"]==(p/"workflow-commit.txt").read_text().strip()==read(p/"cleanup.json")["commit"]
    assert read(p/"cleanup.json")["revocation_requested"] is False
    cfg,rs=prepare(f,h)
    assert {d.name for d in p.iterdir() if d.is_dir()}=={r["run_id"] for r in rs}
    assert len(list(p.glob("budget-*.json")))==len(rs)
    s["compute_usd_estimate"]=(s["finished"]-s["created"])*0.5/3600
    s["tx_gib_before_last_trial"]=sum(read(p/("budget-%03d.json"%(len(rs)-1)))["tx"])/2**30
    s["verified_empty"]=True
    s["trials"]=len(rs)
    s["archive_sha256"]= (p.parent/"archive.sha256").read_text().split()[0]
    prev=s["created"]*1e9
    out=[]
    for ix,r in enumerate(rs):
        path=p/r["run_id"]
        manifest=read(path/"manifest.json")
        t=manifest["start"]["T0"]
        assert prev<t<s["finished"]*1e9
        prev=t
        a=verified(path,r,cfg,WORKER)
        c=a["counts"]
        assert a["run"]==path.name and a["scheduled"]==800 and a["peers"]==32 and a["workers"]==4
        assert a["quality_ok"]==read(path/"summary.json")["quality_ok"]
        chk=digest((path/"checksums.json").read_bytes())
        if not f:
            assert read(ROOT/"frozen.json")["checks"][path.name]==chk and a["quality_ok"]
        out.append(dict(fleet=f,block=r["block"],index=ix+1,trial=r["run_id"],topology=r["topology_seed"],
            budget=r["budget"] or "uncapped",policy=r["schedule"],quality=a["quality_ok"],
            published=c.get("published",0),eligible=24800,received=a["unique"],timely=c.get("on_time",0),
            timely_pct=100*a["deadline_reach"],conservative_pct=100*a["deadline_interval"][0],
            optimistic_pct=100*a["deadline_interval"][1],clock_ms=a["max_clock_ms"],
            host_p95_ms=max(t["p95_ms"] for t in a["host_stats"]),
            host_median_ms=max(t["median_ms"] for t in a["host_stats"]),
            rejected=c.get("reject",0),drops=c.get("drops",0),checksum=chk))
        if (ix+1)%56==0:print("F",f,"verified",ix+1,flush=True)
    bad={z["block"] for z in out if not z["quality"]}
    for z in out:z["included"]=bool(f) and z["block"] not in bad
    s["bad_blocks"]=sorted(bad)
    s["valid"]=sum(z["quality"] for z in out)
    s["max_host_p95_ms"]=max(z["host_p95_ms"] for z in out)
    s["max_clock_ms"]=max(z["clock_ms"] for z in out)
    print("Verified",f,len(out),s["valid"],"invalid blocks",s["bad_blocks"],flush=True)
    return out,s

def compare(f,rows):
    a={(z["block"],z["budget"],z["policy"]):z for z in rows if z["included"]}
    bs=sorted({b for b,k,p in a})
    assert len(a)==28*len(bs)
    def value(b,k,p,field="timely_pct"):
        if k=="average":
            return np.mean([a[b,i,p][field] for i in LEVELS if i])
        return a[b,k,p][field]
    out=[]
    resample=np.random.default_rng(SEED+f).integers(len(bs),size=(4000,len(bs))) if bs else None
    for k in ["average",*LEVELS[:-1],"uncapped"]:
        for p in POLICY:
            x=np.array([value(b,k,p) for b in bs])
            d=np.array([value(b,k,"local") for b in bs])-x
            lo,hi=np.percentile(d[resample].mean(axis=1),[2.5,97.5]) if len(bs)>1 else (None,None)
            rec=dict(fleet=f,budget=k,policy=p,intact=len(bs),mean_pct=float(x.mean()) if bs else None,
                local_minus_policy_pp=float(d.mean()) if bs else None,lo95=lo,hi95=hi,
                local_wins=int((d>0).sum()),ties=int((d==0).sum()))
            for name in ["timely","conservative","optimistic"]:
                rec[name+"_pass"]=sum(value(b,k,p,name+"_pct")>=90 for b in bs) if k!="average" else None
            out.append(rec)
    return out

def thresholds(stats):
    out=[]
    for f in [1,2,3,"all"]:
        for p in POLICY:
            for rule in ["timely","conservative","optimistic"]:
                s=[r for r in stats if r["policy"]==p and (f=="all" or r["fleet"]==f)]
                def passes(k):
                    return min(r[rule+"_pass"] for r in s if r["budget"]==k)>=7
                x=[k for k in LEVELS if k and passes(k)]
                ok=passes("uncapped") and passes(max(LEVELS))
                out.append(dict(fleet=f,policy=p,rule=rule,uncapped=passes("uncapped"),
                    high=passes(max(LEVELS)),lowest_tested=min(x) if ok else None,
                    lower_boundary=bool(x and min(x)==min(k for k in LEVELS if k)),
                    nonmonotone=bool(x and any(k>min(x) and not passes(k) for k in LEVELS))))
    return out

def main(dest,roots):
    assert len(roots)==4
    trial,stats,checks=[],[],[]
    for f,p in enumerate(roots):
        result,s=audit(p,f)
        if f:
            assert checks[-1]["finished"]<s["created"]
            stats.extend(compare(f,result))
        trial.extend(result)
        checks.append(s)
    assert len(set(z["trial"] for z in trial))==len(trial)==696
    assert len(set(s["prefix"] for s in checks))==4
    assert checks[0]["commit"]==read(ROOT/"frozen.json")["source"]["commit"]
    dest.mkdir(parents=True,exist_ok=False)
    save(dest/"trials.csv",trial)
    save(dest/"comparisons.csv",stats)
    save(dest/"thresholds.csv",thresholds(stats))
    write(dest/"verification.json",checks)

if __name__=="__main__":
    main(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
