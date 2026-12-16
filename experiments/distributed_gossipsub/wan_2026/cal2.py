"""Two-site exploratory calibration. See design.json for selection and comparison rules."""
from shift_pilot import base, ctl, design, digest, write, topology, schedule, scale as binary, scale_sha, needs_pair_limit
from experiments.distributed_gossipsub.digitalocean.model import optimize, sample_blocks
from pathlib import Path
from statistics import mean
import csv, itertools, json, math, random, sys, time, tempfile

root=base/"do-cal2-261213"
key=Path.home()/".ssh"/"tnc-cal2-261213"
seed=26814512
primary=[(400,w) for w in (8,10,16,20)]
fallback=[(396,12),(360,15),(340,17),(342,19)]
arms=["staggered","curvature_guided"]
cfg0,src=design("primary")
template=next(x for x in src if x["stage"]=="F1")
def config(setting):
    period,window=setting
    assert period%window==0
    return dict(programme="cal2",status="exploratory_only",seed=seed,sites=["sfo3","nyc3"],
        payload_bytes=512,n_publishers=16,measurement_seconds=period*50/1000,
        publisher_period_ms=period,validator_window_ms=window,warmup_seconds=15,drain_seconds=5,deadline_ms=140,
        clock_targets=dict(cfg0["clock_targets"],cross_vm_error_bound_ms=8),
        optimizer=dict(cfg0["optimizer"],target_capacity=1,seed=seed))
def trialrow(group,rep,setting,arm):
    p,w=setting
    t=seed+dict(screen=0,extra=100,train=200,compare=300)[group]+rep
    block=f"{group}_{rep:02d}_{p}_{w}"
    r=dict(template,run_id=f"shift_cal2_{block}_{arm}",block_id=block,role=group,
        stage="F1" if group=="train" else group,replicate=rep,topology_seed=t,schedule_seed=t+40000,
        schedule=arm,measurement_seconds=p*50/1000,val_cap=int(group!="train"),
        requires_prediction_lock=group=="compare",execution_mode="timing_pilot",status="exploratory_only",
        period=p,window=w)
    r.pop("order")
    needs_pair_limit(r)
    return r
def screen(group):
    rows=[]
    for j in range(2):
        items=(primary if group=="screen" else fallback).copy()
        random.Random(seed+1000+j).shuffle(items)
        rows.extend(trialrow(group,j,s,"staggered") for s in items)
    return rows
def training(setting):
    return [trialrow("train",j,setting,arm) for j,arm in enumerate(["regular","staggered","regular","staggered"])]
def comparison(setting):
    rng=random.Random(seed+2000)
    return [trialrow("compare",j,setting,a) for j in range(10) for a in rng.sample(arms,2)]
def design2():
    assert digest(binary.read_bytes())==scale_sha
    return dict(version=1,seed=seed,worker=scale_sha,config=config(primary[0]),
        hashes={p.name:digest(p.read_bytes()) for p in [Path(__file__),Path(ctl.__file__),Path(ctl.__file__).with_name("model.py"),Path(ctl.__file__).with_name("design.py")]},
        first=screen("screen"),extra_if_needed=screen("extra"),
        options=[dict(setting=list(s),train=training(s),test=comparison(s)) for s in primary+fallback],
        rules=["32 peers, 16 publishers, one admission per window, 140 ms reach, no injected shifts.",
        "Screen each setting twice. Require both passing and mean lower >=70 and mean upper <=90 percent. Choose midpoint nearest 80, tie by shorter window. If no qualifying setting, screen extra list. Stop if none qualify.",
        "Quality requires sampled pair bound <=8 ms, drift per host <=1 ms, mesh, integrity, no publication failures or trace drops, median <=1 ms and p95 <=3 ms both pooled and separately for each host.",
        "Fit existing overflow objective on all passing fresh uncapped training trials at selected setting (minimum three). Freeze phases before new comparison.",
        "Ten independent topology seeds, paired randomized order. Keep all trials. Analyze only complete passing pairs. Report sensitivity including scheduling misses separately.",
        "Mean difference in 140 ms reach in percentage points. Paired two-sided exact sign flips on observed timestamps, plus conservative clock bounds. Exploratory only."])
def read(p):
    return json.loads(p.read_text())
def conf(r):
    return config((r["period"],r["window"]))
def csvout(name,rows):
    if rows:
        with (root/name).open("w",newline="") as f:
            w=csv.DictWriter(f,fieldnames=rows[0])
            w.writeheader()
            w.writerows(rows)
def audit(r,phases=None):
    path=root/r["run_id"]
    files=read(path/"checksums.json")
    assert {"manifest.json","summary.json","post.json","resources.json","0.jsonl.gz","1.jsonl.gz"}<=files.keys()
    assert all(digest((path/k).read_bytes())==v for k,v in files.items())
    m=read(path/"manifest.json")
    assert m["mode"]=="timing_pilot" and m["worker"]==scale_sha and m["trial"]==r
    assert m["epoch_offsets_ns"]==[0,0] and all(x["Window"]==r["window"] and x["K"]==r["val_cap"] for x in m["specs"])
    events=m["start"]["Schedule"]
    assert events==schedule(conf(r),r,phases) and len(events)==800
    assert m["manifest"]["Edges"]==[list(e) for e in topology(r)]
    s=ctl.summarize(path,conf(r))
    assert json.loads(json.dumps(s))==read(path/"summary.json")
    errors=[[],[]]
    arrivals={}
    for slot,node in ctl.records(path):
        for e in node["events"] or []:
            if e["Kind"]=="attempt":
                errors[slot].append(abs(e["Sent"]-events[e["ID"]-1][0])/1e6)
            elif e["Kind"] in ("accept","reject"):
                assert e["Window"]==e["At"]//(r["window"]*1000000)
            elif e["Kind"]=="delivery":
                arrivals.setdefault((node["peer"],e["ID"]),(e["At"]-e["Sent"],8000000*(slot!=e["Pub"]%2)))
    assert len(arrivals)==s["unique"]
    for keyname,factor in [("certain",1),("on_time",0),("possible",-1)]:
        assert sum(t+factor*d<=140000000 for t,d in arrivals.values())==s["counts"].get(keyname,0)
    assert all(len(x)==400 for x in errors)
    med,p95=[[sorted(x)[i] for x in errors] for i in (199,379)]
    c=s["counts"]
    return dict(run=r["run_id"],group=r["role"],rep=r["replicate"],period=r["period"],window=r["window"],arm=r["schedule"],
        passed=s["quality_ok"] and max(med)<=1 and max(p95)<=3,pooled=s["quality_ok"],clock=s["max_clock_ms"],
        sfo_med=med[0],nyc_med=med[1],sfo_p95=p95[0],nyc_p95=p95[1],published=c["published"],drops=c["drops"],
        accepted=c.get("accept",0),rejected=c.get("reject",0),unique=s["unique"],den=24800,delivery=100*s["unique"]/24800,
        low=s["deadline_interval"][0]*100,reach=s["deadline_reach"]*100,high=s["deadline_interval"][1]*100)
def choose(data):
    good=[]
    for p,w in primary+fallback:
        a=[x for x in data if x["passed"] and (x["period"],x["window"])==(p,w) and x["group"] in ("screen","extra")]
        if len(a)==2:
            lo,hi=map(lambda k:mean(x[k] for x in a),("low","high"))
            if lo>=70 and hi<=90:
                good.append((abs((lo+hi)/2-80),w,p))
    if good:
        _,w,p=min(good)
        return p,w
def fit(setting,rows):
    assert len(rows)>=3
    samples=sample_blocks(root,rows)
    assert samples.shape==(50*len(rows),32,16)
    return dict(setting=list(setting),calibration={r["run_id"]:digest((root/r["run_id"]/"checksums.json").read_bytes()) for r in rows},
            design=digest((root/"design.json").read_bytes()),fit=optimize(samples,config(setting)),comparison=comparison(setting))
def contrast(data,gate):
    pairs=[]
    for j in range(10):
        group=[x for x in data if x["group"]=="compare" and x["rep"]==j]
        if len(group)!=2: continue
        a,b=[next(x for x in group if x["arm"]==arm) for arm in arms]
        if not (a[gate] and b[gate]):continue
        pairs.append(dict(rep=j,first=group[0]["arm"],staggered=a["reach"],guided=b["reach"],delta=b["reach"]-a["reach"],
            lower=b["low"]-a["high"],upper=b["high"]-a["low"],total_delta=b["delivery"]-a["delivery"]))
    if not pairs:return {}
    csvout("pairs_"+gate+".csv",pairs)
    ds=[x["delta"] for x in pairs]
    null=[sum(d*s for d,s in zip(ds,signs)) for signs in itertools.product([-1,1],repeat=len(ds))]
    return dict(n=len(ds),wins=sum(d>0 for d in ds),robust_wins=sum(x["lower"]>0 for x in pairs),
        p_two_sided=sum(abs(x)>=abs(sum(ds))-1e-10 for x in null)/len(null),
        **{k:mean(x[k] for x in pairs) for k in ("staggered","guided","delta","lower","upper","total_delta")})
def main(action):
    spec=design2()
    if action=="prepare":
        root.mkdir()
        write(root/"design.json",spec)
        print(digest((root/"design.json").read_bytes()))
        return
    assert read(root/"design.json")==spec
    if action=="test":
        with tempfile.TemporaryDirectory(dir=base) as tmp:
            for r in comparison((400,10))[:2]:
                s=ctl.trial(Path(tmp)/r["run_id"],conf(r),r,base/"wan.exe",phases=list(range(0,320,20)),short=True,pilot_shift_ms=0)
                assert s["counts"]["published"]==48
                print(r["schedule"],s["counts"]["published"])
        return
    live=action=="run"
    assert live or action=="audit"
    stop=time.monotonic()+4800
    dep=None
    data=[]
    def batch(rows,phases=None):
        nonlocal dep
        for r in rows:
            path=root/r["run_id"]
            if not (path/"checksums.json").exists():
                assert live and time.monotonic()<stop and not path.exists()
                if dep is None:
                    ips,cmds,target=ctl.remote("primary",root/"inventory.json",key,binary,known_hosts=root/"hosts")
                    dep=ips,[cmd+["export TNC_PRIVATE_PAIR="+",".join(ips)+";"] for cmd in cmds],target
                for attempt in range(12):
                    try:
                        clocks=ctl.clocks(dep[1],8)
                        break
                    except ValueError as e:
                        print(e,flush=True)
                        time.sleep(15)
                else: raise ValueError("preflight failed")
                for attempt in range(3):
                    try:
                        ctl.trial(path,conf(r),r,binary,dep,phases=phases,pilot_shift_ms=0)
                        break
                    except (RuntimeError,ValueError):
                        if attempt==2 or not path.is_dir() or {x.name for x in path.iterdir()}!={"0.stderr","1.stderr"}: raise
                        dest=root/"startup-errors"/(path.name+"_"+str(time.time_ns()))
                        dest.parent.mkdir(exist_ok=True)
                        path.rename(dest)
                        time.sleep(3)
            a=audit(r,phases)
            data.append(a)
            csvout("results.csv",data)
            print(len(data),a["run"],a["passed"],"clock",round(a["clock"],3),"p95",round(max(a["nyc_p95"],a["sfo_p95"]),3),"reach",round(a["low"],3),round(a["high"],3),flush=True)
    batch(spec["first"])
    if not choose(data):batch(spec["extra_if_needed"])
    setting=choose(data)
    if not setting:raise ValueError("no qualifying setting")
    print("Selected",setting,flush=True)
    train=training(setting)
    batch(train)
    eligible=[r for r,a in zip(train,data[-4:]) if a["passed"]]
    lock=root/"phases.json"
    prediction=fit(setting,eligible)
    if not lock.exists():
        assert live and not any((root/x["run_id"]).exists() for x in comparison(setting))
        write(lock,prediction)
    assert prediction==read(lock)
    sha=digest(lock.read_bytes())
    print("Frozen",sha,prediction["fit"],flush=True)
    batch(comparison(setting),prediction["fit"]["phases_ms"])
    assert sha==digest(lock.read_bytes())
    stats=dict(phase_sha256=sha,setting=setting,primary=contrast(data,"passed"),sensitivity=contrast(data,"pooled"))
    (root/"analysis.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(stats)
if __name__=="__main__": main(sys.argv[1])

