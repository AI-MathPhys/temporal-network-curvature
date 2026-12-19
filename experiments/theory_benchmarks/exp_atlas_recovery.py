"""Restartable Stage 2 recovery. Keep the checkpoint directory private."""
import argparse
import hashlib
import json
import math
import sqlite3
import time
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import pandas as pd
import psutil

import exp_atlas381_stage2_spreading as stage


class Ledger:
    def __init__(self, path, budget, fast=False):
        self.db = sqlite3.connect(path)
        self.db.execute("pragma journal_mode=wal")
        self.db.execute("pragma synchronous=normal")
        self.db.execute("create table if not exists samples (id text primary key, payload text)")
        self.until = time.perf_counter()+budget
        self.proc = psutil.Process()
        self.fast = fast

    def read(self, key):
        item=self.db.execute("select payload from samples where id=?",(str(key),)).fetchone()
        return json.loads(item[0]) if item else {}

    def save(self, key, v):
        self.db.execute("insert or replace into samples values (?,?)",(str(key),json.dumps(v,allow_nan=False)))
        self.db.commit()

    def run(self, key, rec, name, fn, *args):
        if name in rec:
            return
        if time.perf_counter()>self.until:
            raise TimeoutError(name)
        now=time.perf_counter()
        val=fn(*args)
        rec.setdefault("cost",{})[name]=time.perf_counter()-now
        mem=self.proc.memory_info()
        rec.setdefault("process_peak_bytes",{})[name]=getattr(mem,"peak_wset",mem.rss)
        if not np.all(np.isfinite(val)):
            raise ArithmeticError(name+"_pair_ops_budget_exceeded")
        rec[name]=val
        self.save(key,rec)

    def pair(self,key,t,ptr,flat,n,deadline,source,seed,p,limit,init,group,legacy):
        rec=self.read(key)
        ho=10 if key[0]=="orig" else 4
        args=(t,ptr,flat,n,deadline,source,p,limit)
        exact=stage.exact_twohop_and_bounds_strict
        dmp=stage.temporal_dmp_si_strict
        if self.fast:
            from temporal_curvature.strict_dense import compact,dense_exact,dense_dmp
            local,rank,size=compact(flat,n)
            if size<=22000:
                args=(t,ptr,local,size,deadline,int(rank[source]),p,limit)
                exact,dmp=dense_exact,dense_dmp
            elif len(flat)>320000 and "dmp" not in rec:
                from temporal_curvature.strict_sparse import pair_slots,sparse_dmp
                if getattr(self,"last_ptr",None) is not ptr:
                    self.slots=None
                    self.slots=pair_slots(ptr,flat,n)
                    self.last_ptr=ptr
                dmp=lambda *a:sparse_dmp(*a,*self.slots)
        self.run(key,rec,"exact",exact,*args)
        self.run(key,rec,"dmp",dmp,*args)
        args=(t,ptr,flat,n,p,deadline,source)
        self.run(key,rec,"mc",lambda:sum(float(stage.contagion_simple_strict(*args,seed+99991*i)) for i in range(init)))
        if group:
            self.run(key,rec,"group",lambda:[sum(float(stage.contagion_group_unit_strict(
                *args,seed+stride*i,mode)) for i in range(ho))/ho for mode,stride in enumerate((77711,88813))])
        if legacy:
            self.run(key,rec,"legacy",lambda:sum(float(stage.contagion_simple_legacy(*args,seed+66601*i)) for i in range(ho))/ho)
        return rec

    def extra(self,kind,pi,start,count,t,ptr,flat,n,p,deadline,source,seed):
        key=("adaptive",kind,pi,start,count)
        rec=self.read(key)
        self.run(key,rec,"mc",lambda:sum(float(stage.contagion_simple_strict(
            t,ptr,flat,n,p,deadline,source,seed+99991*i)) for i in range(start,start+count)))
        return rec["mc"],rec["cost"]["mc"]

    def profile(self):
        counts={}
        for (raw,) in self.db.execute("select payload from samples"):
            rec=json.loads(raw)
            for method,sec in rec["cost"].items():
                item=counts.setdefault(method,[0,0.,0])
                item[0]+=1
                item[1]+=sec
                item[2]=max(item[2],rec["process_peak_bytes"][method])
        return counts


def execute(job):
    task,path=job
    if path.is_file():
        old=json.loads(path.read_bytes())
        if old["status"]=="evaluated":
            return old["dataset_id"],old["status"]
    budget=task["primary_seconds"] if task["condition"]==(10.,.2) else task["secondary_seconds"]
    ledger=Ledger(path.with_suffix(".sqlite"),budget,task.pop("fast"))
    start=time.perf_counter()
    d,p=task["condition"]
    try:
        task["checkpoint"]=ledger
        row,=stage._worker_network_spreading(task)
    except Exception as exc:
        row=dict(dataset_id=task["dataset_id"],D_over_mu=d,p=p,is_primary=(d,p)==(10,.2),
                 status="computationally_unresolved",reason=repr(exc))
    row.update(profile=ledger.profile(),elapsed_this_session=time.perf_counter()-start,
               pair_limit=task["pair_limit"],budget_seconds=budget)
    ledger.db.close()
    tmp=path.with_suffix(".part")
    tmp.write_text(json.dumps(row,indent=2),encoding="utf8")
    tmp.replace(path)
    return path.name,row["status"],row.get("reason","")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--atlas-dir",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--workers",type=int,default=3)
    ap.add_argument("--primary-seconds",type=int,default=7200)
    ap.add_argument("--secondary-seconds",type=int,default=3600)
    ap.add_argument("--pair-limit",type=int,default=1_000_000_000)
    ap.add_argument("--select",default=".")
    ap.add_argument("--fast",action="store_true")
    args=ap.parse_args()
    root=stage.REPO_ROOT/"data"
    elig=pd.read_csv(root/"atlas381_eligibility.csv").set_index("dataset_id",drop=False)
    sp=pd.read_csv(root/"atlas381_spreading.csv")
    jobs=[]
    for r in sp[(sp.status=="computationally_unresolved") & sp.dataset_id.str.contains(args.select)].sort_values(
            ["is_primary","D_over_mu"],ascending=[False,True],kind="stable").itertuples():
        task=elig.loc[r.dataset_id].to_dict()
        src=args.atlas_dir/task["local_npz_relpath"]
        if not src.exists():
            raise FileNotFoundError(src)
        task.update(condition=(r.D_over_mu,r.p),primary_seconds=args.primary_seconds,
                    secondary_seconds=args.secondary_seconds,pair_limit=args.pair_limit,
                    atlas_dir=str(args.atlas_dir),fast=args.fast)
        directory=args.work/src.stem
        directory.mkdir(exist_ok=True,parents=True)
        marker=directory/"input.sha256"
        if not any(j[1].parent==directory for j in jobs):
            with src.open("rb") as fh:
                sig=hashlib.file_digest(fh,"sha256").hexdigest()
            if marker.exists() and marker.read_text()!=sig:
                raise ValueError("Changed input "+src.name)
            marker.write_text(sig)
        jobs.append((task,directory/f"D{int(r.D_over_mu)}_p{round(100*r.p)}.json"))
    print(len(jobs),"conditions",flush=True)
    with ProcessPoolExecutor(args.workers) as pool:
        from concurrent.futures import as_completed
        for fut in as_completed([pool.submit(execute,j) for j in jobs]):
            print(fut.result(),flush=True)


if __name__=="__main__":
    main()
