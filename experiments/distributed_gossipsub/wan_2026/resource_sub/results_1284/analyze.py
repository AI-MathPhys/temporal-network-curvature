"""Recompute all paired contrasts from trials.csv. No private inputs or network."""
import csv
from pathlib import Path
import numpy as np

BASE=Path(__file__).resolve().parent

def read(name):
    with (BASE/name).open(encoding="utf-8",newline="") as f:
        return list(csv.DictReader(f))

def save(name,rows):
    with (BASE/name).open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=rows[0],lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

def calculate():
    grouped={}
    for r in read("trials.csv"):
        if r["analysis"]!="matched":
            continue
        assert r["quality"]=="True"
        resource=r["slots"] or r["jobs_s"] or "uncapped"
        key=(r["campaign"],r["deployment"],r["arm"],resource)
        block=int(r["block"])
        group=grouped.setdefault(key,{}).setdefault(block,{})
        assert r["policy"] not in group
        group[r["policy"]]=np.array([int(r[k]) for k in ["timely","certain","possible"]])*100/int(r["eligible"])
    for d in ["F1","F2a","F2b","F3"]:
        levels=[v for (c,t,a,k),v in grouped.items() if c=="B" and d==t and k!="uncapped"]
        assert len(levels)==6
        grouped["B",d,"T4","average"]={
            b:{p:np.mean([v[b][p] for v in levels],axis=0) for p in levels[0][b]}
            for b in levels[0]}
    contrasts=[]
    matched=[]
    for (c,d,a,k),g in sorted(grouped.items()):
        target="guided" if c=="A" else "local"
        seed=20261220 if (c,d)==("A","F1") else (20261220 if c=="A" else 69620261221)+int(d[1])
        n=len(g)
        indices=np.random.default_rng(seed).integers(n,size=(4000,n))
        for p in sorted(g[min(g)]):
            if p==target:
                continue
            tags=dict(campaign=c,deployment=d,arm=a,resource=k,guided=target,comparator=p)
            values=[]
            for b in sorted(g):
                x,y=g[b][target],g[b][p]
                diff=x-y
                values.append(diff)
                matched.append(dict(**tags,block=b,guided_pct=x[0],comparator_pct=y[0],
                    difference_pp=diff[0],conservative_pp=diff[1],optimistic_pp=diff[2],
                    adverse_pp=x[1]-y[2],favourable_pp=x[2]-y[1]))
            z=np.array(values)
            lo,hi=np.percentile(z[indices,0].mean(axis=1),[2.5,97.5]) if n>=3 else ("","")
            contrasts.append(dict(**tags,blocks=n,wins=int((z[:,0]>0).sum()),
                ties=int((z[:,0]==0).sum()),mean_pp=z[:,0].mean(),lo95=lo,hi95=hi,
                conservative_pp=z[:,1].mean(),optimistic_pp=z[:,2].mean()))
    return matched,contrasts

if __name__=="__main__":
    matched,contrasts=calculate()
    save("matched_blocks.csv",matched)
    save("contrasts.csv",contrasts)
