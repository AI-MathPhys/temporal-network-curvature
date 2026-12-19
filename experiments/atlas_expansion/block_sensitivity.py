"""Additional large-stream diagnostics, kept out of the frozen propensity priority ladder."""
import os,sys
from pathlib import Path
import numpy as np
import pyarrow.parquet as pq
from project import parquet_paths
from combine import load
from evaluate import run,propensity as gp


def block(name,start,budget):
    times=[]
    groups=[]
    pos=0
    for path in parquet_paths(name):
        p=pq.ParquetFile(path)
        if pos+p.metadata.num_rows<=start:
            pos+=p.metadata.num_rows
            continue
        for i in range(p.num_row_groups):
            size=p.metadata.row_group(i).num_rows
            if pos+size>start:
                lo=max(0,start-pos)
                df=p.read_row_group(i,columns=["ts","src","dst"]).slice(lo,min(size-lo,start+budget-pos-lo))
                times.append(df.column(0).to_numpy())
                a,b=df.column(1).to_numpy(),df.column(2).to_numpy()
                groups.extend(zip(np.minimum(a,b).tolist(),np.maximum(a,b).tolist()))
            pos+=size
            if pos>=start+budget:break
        if pos>=start+budget:break
    t=np.concatenate(times)
    assert len(t)==len(groups)==budget and (np.diff(t)>=0).all()
    return t,groups


def evaluate(name):
    meta=load(Path("arrays")/(name+".json"))
    n=meta["events"]
    result=[]
    for label,start,budget in [("early",0,150000),("middle",(n-150000)//2,150000),
            ("late",n-150000,150000),("early",0,400000),("early",0,1000000)]:
        times,groups=block(name,start,budget)
        item=dict(dataset_id=meta["dataset_id"],status="loaded",event_class="native_event",
            storage_mode="ordered_parquet",full_events=n,analysis_events=budget,sampling=label,
            times=(times-meta["time_origin"])/meta["ticks_per_second"],groups=groups,
            stream_mean_order=2.,stream_max_order=2,stream_frac_order_ge3=0.)
        for cap in ([2000] if budget==150000 else [2000,5000]):
            row=gp._annotate_dual_qual(gp.score_dataset_group_propensity(item,max_candidates=cap,seed=gp.SEED))
            result.append(dict(row,stream=name,block=label,start_index=start,event_budget=budget,candidate_cap=cap))
        print(name,label,budget,flush=True)
    return result


if __name__=="__main__":
    os.chdir(sys.argv[1])
    for name in sys.argv[2:]:
        run(Path("analysis")/name,"block_sensitivity",lambda:evaluate(name))
