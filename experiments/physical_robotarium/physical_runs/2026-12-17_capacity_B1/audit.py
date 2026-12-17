"""Offline audit of full simulator output, including paired trajectories."""
import csv
import hashlib
import json
import numpy as np
from build import ROOT, build, digest
from replay import DT, INFO, END, parse, replay, require


def table(name, rows):
    with (ROOT/name).open("w",newline="",encoding="utf8") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def check(r):
    name=r["name"]
    d=ROOT/"work"/name
    log=d/"stdout.log"
    trace=d/(name+".npz")
    s=parse(log)
    o=json.loads((d/"observed.json").read_text())
    require(s==json.loads((d/(name+".json")).read_text()),"Log differs from saved record")
    require(o["sha256"]==r["sha256"] and o["stopped"] and not o["errors"] and not o["warnings"],"Simulator diagnostics")
    require(o["total_steps"]==o["initialization_steps"]+END+1 and o["initialization_steps"]>0
            and o["total_s"]==o["total_steps"]*DT<=r["estimate_s"],"Timing")
    require(o["init_min_center_m"]>.135 and np.all(np.array(o["init_max_abs_xy"])<=[1.54500001,.94500001]),"Initialization")
    with np.load(trace,allow_pickle=False) as z:
        p,u,g=z["poses"],z["controls"],z["goals"]
    rec=replay(s,r,p)
    require(u.shape==g.shape==(END,2,8) and np.isfinite(u).all() and np.isfinite(g).all(),"Commands")
    require(np.allclose(p[[0,INFO,-1]],[s["initial"],s["task_start"],s["final"]])
            and np.allclose(p[-1],o["final_after_stop"]),"Pose snapshots")
    require(rec["completed"]==r["predicted"],"Simulator completion shortfall")
    xy=p[:,:2]
    c=xy+.025*np.stack((np.cos(p[:,2]),np.sin(p[:,2])),axis=1)
    i,j=np.triu_indices(8,1)
    sep=float(np.linalg.norm(c[:,:,i]-c[:,:,j],axis=1).min())
    rim=float((abs(u[:,0])+.055*abs(u[:,1])).max())
    require(sep>.135 and abs(sep-s["min_center_m"])<1e-9 and rim<=.19000001 and abs(rim-s["peak_rim"])<1e-9
            and (abs(xy).max(axis=(0,2))<=[1.545,.945]).all(),"Geometry or wheel limit")
    h=hashlib.sha256()
    for arr in [p[:INFO+1],u[:INFO],g[:INFO]]:
        h.update(arr.tobytes())
    return dict(order=r["order"],seed=r["seed"],arm=r["schedule"]+str(r["capacity"]),predicted=r["predicted"],
                **rec,visits=len(s["visits"]),total_s=o["total_s"],tour_s=s["tour_s"],
                last_cycle_s=round((max(v[3] for v in s["milestones"])-INFO)*DT,3),
                min_m=sep,init_min_m=o["init_min_center_m"],max_rim_m_s=rim,
                approach_sha256=h.hexdigest(),trace_sha256=digest(trace),log_sha256=digest(log),script_sha256=r["sha256"])


def main():
    rows=build()
    require(len(rows)==40 and len(set(r["sha256"] for r in rows))==40,"Batch size or duplication")
    data=[]
    for r in rows:
        try:
            data.append(check(r))
        except Exception as exc:
            raise ValueError(r["name"]) from exc
    blocks=[]
    for seed in range(930001,930011):
        quartet=[r for r in data if r["seed"]==seed]
        require(len(quartet)==4 and len(set(r["approach_sha256"] for r in quartet))==1,"Unmatched approaches")
        scores={r["arm"]:r["completed"] for r in quartet}
        d1=scores["A1"]-scores["B1"]
        d2=scores["A2"]-scores["B2"]
        require(d1>0>d2,"Missing reversal")
        blocks.append(dict(seed=seed,**scores,d1=d1,d2=d2,interaction=d1-d2))
    contrasts=np.array([[b[k] for k in ("d1","d2","interaction")] for b in blocks])
    draws=np.random.default_rng(92017).integers(0,10,(10000,10))
    means=contrasts[draws].mean(axis=1)
    summary=dict(status="Local simulator validation passed",plan_sha256=digest(ROOT/"plan.json"),
        verified_runs=len(data),matched_quartets=len(blocks),
        totals={k:sum(r[k] for r in data) for k in ("visits","offers","accepted","completed","unfinished")},
        completed_per_run={a:[b[a] for b in blocks] for a in ("A1","B1","A2","B2")},
        simulator_ranges={k:[min(r[k] for r in data),max(r[k] for r in data)]
                          for k in ("total_s","tour_s","last_cycle_s","min_m","init_min_m","max_rim_m_s")},
        paired_means_A1_B1_A2_B2_interaction=contrasts.mean(axis=0).tolist(),
        bootstrap_percentiles_2_5_97_5=np.percentile(means,[2.5,97.5],axis=0).tolist(),
        caution="Deterministic simulation. Constant contrasts give zero bootstrap spread and no estimate of hardware uncertainty.")
    table("queue.csv",rows)
    table("validation.csv",data)
    table("paired.csv",blocks)
    text=json.dumps(summary,indent=2,allow_nan=False)
    (ROOT/"summary.json").write_text(text+"\n")
    print(text)


if __name__=="__main__":
    main()
