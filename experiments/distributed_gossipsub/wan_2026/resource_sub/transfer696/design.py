"""Separate Singapore calibration and common-allocation validation."""
import random
from pathlib import Path
from core.design import digest, topology, write
from core.model import optimize, delay_aware
from freeze import read, verified, deployment, traces
from protocol import CFG, row, assignments
from hosted import WORKER

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "confirmation/plan.json"
H = "d07f35edbf575f5b1b7025339d9d95b9579c1774cd3ce5a871ef8960d2e45261"
POLICY = ["staggered","delay","transfer","local"]
LEVELS = [40,48,56,64,72,80,0]
SITES = ["sfo2","nyc1","lon1","sgp1"]
SEED = 69620261221

def rows(f):
    assert f in range(4)
    ans=[]
    for b in range(1,9 if f else 13):
        seed=SEED+100*f+b
        batch=[]
        # Each host gets exactly a quarter of all slots. Same nested
        # receiver order at every level and for every policy in the block.
        hosts=[list(range(i,32,4)) for i in range(4)]
        rng=random.Random(seed+10000)
        for host in hosts:
            rng.shuffle(host)
        for p in POLICY if f else ["staggered","synchronized"]:
            for k in LEVELS if f else [0]:
                r=row(f,b,"T4" if f else "pilot",p,str(k) if k else "free")
                r.update(topology_seed=seed,schedule_seed=seed+1000,budget=k,
                         run_id="F%d_b%02d_SG696_%s_%02d"%(f,b,p,k))
                if k:
                    q,rem=divmod(k,32)
                    slots=[q]*32
                    for host in hosts:
                        for i in host[:rem//4]:
                            slots[i]+=1
                    r["slots"]=slots
                batch.append(r)
        random.Random(seed+1000).shuffle(batch)
        ans.extend(batch)
    return ans

def test():
    assert digest(OLD.read_bytes())==H
    assert read(OLD)["source"]["binary"]==WORKER
    allrows=[r for f in range(4) for r in rows(f)]
    assert len(allrows)==len(set(r["run_id"] for r in allrows))==696
    graphs={tuple(topology(r)) for r in allrows}
    assert len(graphs)==36 and not graphs.intersection(tuple(topology(r)) for f in range(4) for r in assignments(f))
    for f in range(1,4):
        for b in range(1,9):
            group=[r for r in rows(f) if r["block"]==b]
            assert len(group)==28 and len({(r["schedule"],r["budget"]) for r in group})==28
            for k in LEVELS:
                v={tuple(r.get("slots",[])) for r in group if r["budget"]==k}
                assert len(v)==1
                slots=v.pop()
                assert all(sum(slots[i::4])==k//4 for i in range(4))
    print("696 unique trials, 36 new graphs, common allocation verified")

def prepare(f,h):
    test()
    if not f:
        assert h==H
        return CFG,rows(0)
    path=ROOT/"frozen.json"
    assert digest(path.read_bytes())==h
    obj=read(path)
    assert obj["source"]["regions"]==SITES and obj["source"]["binary"]==WORKER
    assert obj["phases"]["transfer"]==read(OLD)["grid"]["cfg"]["phases"]["guided"]
    assert obj["phases"]["staggered"]==CFG["phases"]["staggered"]
    assert obj["levels"]==LEVELS and obj["original"]==H
    assert set(obj["phases"])==set(POLICY)
    for phases in obj["phases"].values():
        assert len(phases)==16 and all(type(a)==int and 0<=a<400 and a%5==0 for a in phases)
    assert digest((ROOT/"design.py").read_bytes())==obj["design"]
    return dict(CFG, phases=obj["phases"]),rows(f)

def fit(src,dest):
    cfg,rs=prepare(0,H)
    lock=deployment(src)
    assert lock["fleet"]==0 and lock["plan"]==H and lock["regions"]==SITES and lock["binary"]==WORKER
    assert {p.name for p in src.iterdir() if p.is_dir()}=={r["run_id"] for r in rs}
    hashes={}
    for r in rs:
        p=src/r["run_id"]
        summary=verified(p,r,cfg,WORKER)
        assert summary["quality_ok"] and summary["counts"]["published"]==800
        hashes[p.name]=digest((p/"checksums.json").read_bytes())
    x=traces(src,rs,"accept").reshape(-1,32,16)
    ph=dict(staggered=CFG["phases"]["staggered"],
            transfer=read(OLD)["grid"]["cfg"]["phases"]["guided"],
            delay=delay_aware(x,CFG)["phases_ms"],local=optimize(x,CFG)["phases_ms"])
    write(dest,dict(source=lock,original=H,design=digest((ROOT/"design.py").read_bytes()),
                    checks=hashes,levels=LEVELS,phases=ph))
    print("Frozen",digest(dest.read_bytes()),ph)

if __name__=="__main__":
    import sys
    if len(sys.argv)==1:
        test()
    else:
        fit(Path(sys.argv[1]),Path(sys.argv[2]))
