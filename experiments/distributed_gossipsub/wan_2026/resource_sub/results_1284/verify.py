"""Verify the public release from the numeric measurements. Requires NumPy."""
import hashlib
from collections import Counter
import numpy as np
from analyze import BASE, calculate, read

if not __debug__:
    raise RuntimeError("Run without -O so validation checks remain enabled.")

def check_files():
    for line in (BASE/"SHA256SUMS").read_text().splitlines():
        h,name=line.split("  ",1)
        assert hashlib.sha256((BASE/name).read_bytes()).hexdigest()==h,name

def measurements():
    trials=read("trials.csv")
    assert len(trials)==len(set(r["trial"] for r in trials))==1284
    assert Counter(r["campaign"] for r in trials)=={"A":588,"B":696}
    assert Counter(r["analysis"] for r in trials)=={"calibration":36,"matched":1196,"split_block":52}
    assert [r["trial"] for r in trials if r["quality"]!="True"]==["F2_b04_SG696_staggered_40"]
    original=[]
    for name in ["campaign_588/amsterdam/pilot","campaign_588/amsterdam/F1-trials",
                 "campaign_588/singapore/trials","campaign_696/trials"]:
        original.extend(read(name+".csv"))
    ref={r.get("run") or r["trial"]:r for r in original}
    assert len(original)==len(ref)==1284
    host=read("host_timing.csv")
    assert len(host)==5136
    end={(r["run"],r["source"],r["recipient"]):r for r in read("campaign_588/singapore/endpoints.csv")}
    assert len(end)==6144
    matched_slots={}
    for d in read("deployments.csv"):
        key=d["campaign"]+"_"+d["deployment"]
        sites=d["sites"].split()
        group=[r for r in trials if r["campaign"]+"_"+r["deployment"]==key]
        assert len(group)==int(d["trials"])
        with np.load(BASE/"measurements"/(key+".npz"),allow_pickle=False) as z:
            lat,pub,sent,target,slots=[z[k] for k in ["latency_ns","publisher","sent_ns","target_ns","slots"]]
        assert lat.shape==(len(group),800,32) and pub.shape==sent.shape==target.shape==(len(group),800)
        for j,r in enumerate(group):
            assert int(r["array_index"])==j and int(r["published"])==800
            assert np.array_equal(np.bincount(pub[j]),[50]*16)
            assert int(slots[j].sum())==int(r["slots"] or 0)
            if r["campaign"]=="B" and r["arm"]=="T4":
                akey=(r["topology_seed"],r["slots"])
                assert matched_slots.setdefault(akey,slots[j].tolist())==slots[j].tolist()
            y=lat[j]
            eligible=pub[j,:,None]!=np.arange(32)
            xsite=pub[j]%4
            delta=(xsite[:,None]!=np.arange(32)%4)*8000000
            seen=y!=-(2**63)
            assert not (seen & ~eligible).any()
            metrics=dict(eligible=eligible,received=seen,timely=seen&(y<=140000000),
                         certain=seen&(y<=140000000-delta),possible=seen&(y<=140000000+delta))
            old=ref[r["trial"]]
            assert old.get("valid",old.get("quality"))==r["quality"]
            if "included" in old:
                assert (old["included"]=="True")==(r["analysis"]=="matched")
            for k,mask in metrics.items():
                assert mask.sum()==int(r[k]),(r["trial"],k)
                if k in old:assert int(old[k])==int(r[k])
            assert int(r["eligible"])==24800
            assert abs(float(r["timely_pct"])-100*int(r["timely"])/24800)<1e-10
            if (r["trial"],sites[0],sites[0]) in end:
                for i,src in enumerate(sites):
                    for q,dst in enumerate(sites):
                        line=end.pop((r["trial"],src,dst))
                        for k,mask in metrics.items():
                            assert mask[xsite==i,q::4].sum()==int(line[k])
    assert not end
    print("Verified 1,284 trials, 31,843,200 eligible pairs and all regional counts.")

def comparisons():
    blocks,totals=calculate()
    for name,rows in [("matched_blocks.csv",blocks),("contrasts.csv",totals)]:
        for x,y in zip(read(name),rows,strict=True):
            for k,v in y.items():
                if isinstance(v,(float,np.floating)):
                    assert abs(float(x[k])-v)<1e-8
                else:
                    assert x[k]==str(v)
    def check(c,d,a,k,p,diff,l,h):
        x,=[r for r in totals if (r["campaign"],r["deployment"],r["arm"],r["resource"],r["comparator"])==(c,d,a,k,p)]
        for field,v in [("mean_pp",diff),("lo95",l),("hi95",h)]:
            if v:assert abs(float(x[field])-float(v))<0.000051,(d,a,k,p,field,x[field],v)
            else:assert x[field]==""
    for r in read("campaign_588/amsterdam/paired.csv"):
        check("A","F1",r["arm"],r["resource"].replace("unlimited","uncapped"),r["contrast"].split()[-1],
              r["paired_difference_pp"],r["bootstrap_lower"],r["bootstrap_upper"])
    for r in read("campaign_588/singapore/comparisons.csv"):
        if r["policy"]!="guided":
            check("A",r["fleet"],r["arm"],r["resource"],r["policy"],r["guided_minus_policy_pp"],r["lower95_pp"],r["upper95_pp"])
    for r in read("campaign_696/comparisons.csv"):
        if r["policy"]!="local":
            check("B",r["fleet"],"T4",r["budget"],r["policy"],r["local_minus_policy_pp"],r["lo95"],r["hi95"])
    print("Verified",len(blocks),"paired block differences and",len(totals),"contrasts.")

if __name__=="__main__":
    check_files()
    measurements()
    comparisons()
