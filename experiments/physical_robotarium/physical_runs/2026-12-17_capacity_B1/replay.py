"""Validate the portable stdout record. With NPZ, recompute dwell intervals from poses."""
import argparse
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
DT, INFO, END = .033, 7273, 9092


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def parse(log):
    text = Path(log).read_text(encoding="utf8",errors="replace")
    lines = [x.split("TNCB_RESULT ",1)[1] for x in text.splitlines() if "TNCB_RESULT " in x]
    require(len(lines)==1, "Expected exactly one TNCB_RESULT record")
    return json.loads(lines[0])


def geometry(seed):
    ids = np.random.default_rng(seed).permutation(np.arange(2,8)).reshape(2,3)
    home = np.zeros((2,8))
    home[:, :2] = [[-.28,.28],[-.3,-.3]]
    for b, sign in enumerate([-1,1]):
        home[0,ids[b]] = sign*1.1
        home[1,ids[b]] = [-.6,0,.6]
    away = home.copy()
    away[0,2:] *= .65/1.1
    return ids,home,away


def replay(s, row, poses=None):
    for key in ["name","schedule","capacity","seed"]:
        require(s[key]==row[key], "Mismatched "+key)
    require(s["protocol"]=="TNC-B1" and s["stopped"] and s["schedule_complete"],"Protocol, stop or tour failure")
    require((s["dt"],s["info_steps"],s["task_steps"],s["task_radius"],s["hold_ticks"])==
            (DT, INFO, END-INFO, .05, 10),"Changed protocol settings")
    require(s["min_center_m"]>.135 and s["peak_rim"]<=.19000001
            and np.all(np.array(s["xy_max"]) <= [1.545,.945]),"Check safety measurements")
    ids,home,away = geometry(s["seed"])
    require(np.allclose(home,s["home"]) and np.allclose(away,s["checkpoint"]),"Wrong lanes")
    init=home.copy()
    init[:,:2]=[[-.7,.7],[-.6,-.6]]
    for key,expected in [("initial",init),("task_start",home)]:
        seen=np.asarray(s[key])
        require(seen.shape==(3,8) and np.isfinite(seen).all() and
                np.max(np.linalg.norm(seen[:2]-expected,axis=0))<=.051,"Check "+key)
    require(np.isfinite(s["final"]).all() and np.shape(s["final"])==(3,8),"Final poses")
    stages=s["stages"]
    require(len(stages)==36 and np.all(np.diff(stages)>0) and stages[-1]<INFO and
            abs(stages[-1]*DT-s["tour_s"])<1e-7,"Stage timing")
    require(len(s["visits"])==36 and np.shape(s["slots"])==(2,6),"Missing physical visit or slot")
    require(all(v in (0,1,2) for col in s["slots"] for v in col),"Wrong row")
    seed=row["seed"]
    rng=np.random.default_rng([seed,204])
    for b in range(2):
        if row["schedule"]=="A":
            slots=(np.array([0,0,0,0,1,2])+seed+b)%3
        elif b==seed%2:
            slots=(np.tile([1,2],3)+seed//2)%3
        else:
            slots=np.tile(np.arange(3),2)
        require(np.array_equal(rng.permutation(slots),s["slots"][b]),"Offer schedule differs from assigned seed")
    n=[0]*8
    jobs=[0]*8
    history=[]
    prior={}
    for idx,(stage,b,j,start,end,distance) in enumerate(s["visits"]):
        epoch,slot=divmod(idx//2,3)
        require((stage,b,j)==(epoch*6+slot,idx%2,ids[idx%2,slot]),"Unexpected physical visit")
        require((stages[stage-1] if stage else -1)<start and end==stages[stage] and end-start>=10
                and 0<=distance<=.46,"Contact gate")
        if poses is not None:
            xy=poses[start:end+1,:2]
            d=np.linalg.norm(xy[:,:,b]-xy[:,:,j],axis=1)
            goal=np.array([.7 if b else -.7, .6*(slot-1)])
            require(abs(d.max()-distance)<1e-9 and np.linalg.norm(xy[:,:,b]-goal,axis=1).max()<=.02500001,
                    "Trace contradicts contact")
            if j in prior:
                between=poses[prior[j]:start,:2]
                require(np.linalg.norm(between[:,:,b]-between[:,:,j],axis=1).max()>=.54,"Repeated visit without separation")
            prior[j]=end
        if slot==s["slots"][b][epoch]:
            n[j]+=1
            take=n[j]<=row["capacity"]
            jobs[j]+=int(take)
            history.append([epoch,b,j,end,take])
    expected=[4,4,1,1,1,1] if row["schedule"]=="A" else [3,3,2,2,2,0]
    require(len(history)==12 and sorted(n[2:],reverse=True)==expected and history==s["offers"]
            and n==s["offered"] and jobs==s["accepted"] and sum(jobs)==row["predicted"],"Offer or acceptance mismatch")
    phases=[0]*8
    last=[INFO-1]*8
    for j,phase,start,end,peak,x,y in s["milestones"]:
        require(2<=j<8 and jobs[j]>0 and phase==phases[j] and phase<=2*jobs[j],"Unassigned or out-of-order leg")
        target=(away if phase%2 else home)[:,j]
        require(last[j]<start and end-start==10 and end<=END and
                np.linalg.norm([x,y]-target)<=peak+1e-9 and 0<=peak<=.05,"Invalid shuttle dwell")
        if poses is not None:
            segment=poses[start:end+1,:2,j]
            require(abs(np.linalg.norm(segment-target,axis=1).max()-peak)<1e-9
                    and np.allclose(segment[-1],[x,y]),"Trace contradicts dwell")
        last[j]=end
        phases[j]+=1
    done=[max(0,(p-1)//2) for p in phases]
    require(done==s["completed"] and sum(done)==s["score"],"Completion mismatch")
    if poses is not None:
        # Independent detection using first contiguous windows. A partial cycle earns no credit.
        require(poses.shape==(END+1,3,8) and np.isfinite(poses).all(),"Bad trace")
        for j in range(2,8):
            a=INFO
            seen=[]
            for phase in range(1+2*jobs[j] if jobs[j] else 0):
                target=(away if phase%2 else home)[:,j]
                good=np.linalg.norm(poses[a:,:2,j]-target,axis=1)<=.05
                if len(good)<11:
                    break
                starts=np.flatnonzero(np.convolve(good.astype(int),np.ones(11),"valid")==11)
                if not len(starts):
                    break
                a+=int(starts[0])+11
                seen.append(a-1)
            require(seen==[v[3] for v in s["milestones"] if v[0]==j],"Independent detection mismatch")
    return dict(name=row["name"],offers=sum(n),accepted=sum(jobs),completed=sum(done),
                unfinished=sum(jobs)-sum(done),trace_checked=poses is not None)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("log",type=Path)
    p.add_argument("--trace",type=Path)
    p.add_argument("--name",required=True,help="Expected experiment name from plan.json")
    args=p.parse_args()
    row,=[r for r in json.loads((ROOT/"plan.json").read_text())["trials"] if r["name"]==args.name]
    s=parse(args.log)
    poses=np.load(args.trace, allow_pickle=False)["poses"] if args.trace else None
    print(json.dumps(replay(s,row,poses)))
    for line in args.log.read_text(errors="replace").splitlines():
        if any(k in line.lower() for k in ("exception","traceback","failed","violation","collision","error:")):
            print("Review additional log diagnostics")
            break
