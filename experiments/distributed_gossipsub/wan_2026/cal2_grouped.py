"""Additional exploratory live control, selected after seeing initial comparisons.
Only training data choose the rotation. Keep the first comparison unchanged.
The existing scheduler's 'curvature_guided' branch is used for both arms as
the explicit phase-vector transport. actual_arm names the intervention.
"""
from cal2 import *
import numpy as np
import statistics
control="grouped_staggered"
guided="curvature_guided"
setting=(400,20)
lockfile=root/"grouped_lock.json"
sha="f79ded4b5895f7e206dae17470bff3492247556a2b448f9b03d825776b9edaf9"
def plan_followup():
    prediction=read(root/"phases.json")
    assert digest((root/"phases.json").read_bytes())==sha and prediction["setting"]==list(setting)
    assert design2()==read(root/"design.json")
    tr=training(setting)
    for r in tr:
        assert digest((root/r["run_id"]/"checksums.json").read_bytes())==prediction["calibration"][r["run_id"]]
        assert audit(r)["passed"]
    b=sample_blocks(root,tr).reshape(-1,16)
    ii,jj=np.where(np.isfinite(b))
    def loss(phases):
        bins=((b[ii,jj]+np.array(phases)[jj])//20).astype(int)%20
        counts=np.bincount(ii*20+bins)
        return float(100*np.maximum(counts-1,0).sum()/len(ii))
    def phase(rotation):
        return [25*(j//2+8*(j%2))+rotation for j in range(16)]
    scores=[dict(rotation=d,loss=loss(phase(d))) for d in (0,5,10,15)]
    ph=phase(min(scores,key=lambda x:x["loss"])["rotation"])
    assert sorted(np.diff(sorted(ph)+[min(ph)+400]))==[25]*16
    rng=random.Random(seed+4000)
    rows=[]
    for j in range(10):
        for arm in rng.sample([control,guided],2):
            t=seed+600+j
            r=dict(trialrow("compare",j,setting,guided),run_id=f"shift_cal2_grouped_{j:02d}_{arm}",
                stage="grouped",block_id=f"grouped_{j:02d}",role="grouped",actual_arm=arm,
                topology_seed=t,schedule_seed=t+40000)
            needs_pair_limit(r)
            rows.append(r)
    return dict(stage="Additional exploratory control selected during primary run. Same quality and analysis rules.",
        script=digest(Path(__file__).read_bytes()),phase_sha=sha,arms={control:ph,guided:prediction["fit"]["phases_ms"]},
        rotation_losses=scores,rows=rows,interpretation="actual_arm identifies the policy. schedule is the code path for a custom phase vector.")
def paired(data,gate):
    pairs=[]
    for j in range(10):
        block=[x for x in data if x['rep']==j]
        assert len(block)==2
        a,b=[next(x for x in block if x["arm"]==arm) for arm in [control,guided]]
        if a[gate] and b[gate]:
            pairs.append(dict(rep=j,first=block[0]["arm"],grouped=a["reach"],guided=b["reach"],delta=b["reach"]-a["reach"],
                    lower=b["low"]-a["high"],upper=b["high"]-a["low"],total_delta=b["delivery"]-a["delivery"]))
    if not pairs:return {}
    csvout("grouped_pairs_"+gate+".csv",pairs)
    ds=[x["delta"] for x in pairs]
    null=[sum(d*s for d,s in zip(ds,signs)) for signs in itertools.product([-1,1],repeat=len(ds))]
    return dict(n=len(ds),wins=sum(d>0 for d in ds),robust_wins=sum(x["lower"]>0 for x in pairs),
        p_two_sided=sum(abs(x)>=abs(sum(ds))-1e-10 for x in null)/len(null),
        **{k:mean(x[k] for x in pairs) for k in ("grouped","guided","delta","lower","upper","total_delta")})
def run(action):
    plan=plan_followup()
    if action=="prepare":
        assert not any((root/r["run_id"]).exists() for r in plan["rows"])
        write(lockfile,plan)
        print(plan["rotation_losses"],plan["arms"],digest(lockfile.read_bytes()))
        return
    assert action in ("audit","run") and plan==read(lockfile)
    assert read(root/"analysis.json")["phase_sha256"]==sha
    dep=None
    stop=time.monotonic()+2200
    data=[]
    for r in plan["rows"]:
        path=root/r["run_id"]
        ph=plan["arms"][r["actual_arm"]]
        if not (path/"checksums.json").exists():
            assert action=="run" and time.monotonic()<stop and not path.exists()
            if dep is None:
                ips,cmds,target=ctl.remote("primary",root/"inventory.json",key,binary,known_hosts=root/"hosts")
                dep=ips,[cmd+["export TNC_PRIVATE_PAIR="+",".join(ips)+";"] for cmd in cmds],target
            for attempt in range(8):
                try:
                    ctl.clocks(dep[1],8)
                    break
                except ValueError as e:
                    print(e,flush=True)
                    time.sleep(15)
            else: raise ValueError("preflight failed")
            for attempt in range(3):
                try:
                    ctl.trial(path,conf(r),r,binary,dep,phases=ph,pilot_shift_ms=0)
                    break
                except (RuntimeError,ValueError):
                    if attempt==2 or not path.is_dir() or {x.name for x in path.iterdir()}!={"0.stderr","1.stderr"}:raise
                    dest=root/"startup-errors"/(path.name+"_"+str(time.time_ns()))
                    dest.parent.mkdir(exist_ok=True)
                    path.rename(dest)
                    time.sleep(3)
        a=audit(r,ph)
        a["arm"]=r["actual_arm"]
        data.append(a)
        csvout("grouped_results.csv",data)
        print(len(data),a["run"],a["passed"],"clock",round(a["clock"],3),"p95",round(max(a["nyc_p95"],a["sfo_p95"]),3),"reach",round(a["low"],3),round(a["high"],3),flush=True)
    assert read(lockfile)==plan
    stats=dict(grouped_lock=digest(lockfile.read_bytes()),primary=paired(data,"passed"),sensitivity=paired(data,"pooled"))
    (root/"grouped_analysis.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(stats)
if __name__=="__main__":run(sys.argv[1])
