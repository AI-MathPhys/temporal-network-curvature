"""Count each source once under the published accounting rule. Separate discrete slots."""
from pathlib import Path
import sys,json
import pandas as pd
import numpy as np
import pyarrow.parquet as pq

def run(catalogue,base,out):
    cat=pd.read_csv(catalogue,low_memory=False)
    cat=cat[cat.accounting_reason.ne("External corpus")].copy()
    assert cat.record_id.is_unique
    def compute(panel,frame):
        x=frame[~frame.is_composite_bundle].sort_values(["events","record_id"],ascending=[False,True],kind="stable")
        y=x.drop_duplicates("mirror_id")
        z=y[~(y.family_id.isin(["canonical:stackexchange","canonical:amazon-reviews"])&y.duplicated("family_id"))]
        return dict(panel=panel,records=len(frame),with_counts=frame.events.notna().sum(),
            raw_catalogue=int(frame.events.sum()),mirror_deduplicated=int(y.events.sum()),
            nonredundant=int(z.events.sum()),contributing_records=int((z.events>0).sum()),
            contributing_families=z[z.events>0].family_id.nunique())
    rows=[compute("frozen",cat)]
    assert (rows[0]["raw_catalogue"],rows[0]["mirror_deduplicated"],rows[0]["nonredundant"])==(7470416255,4784276270,4701913086)
    arr=[]
    for name in ["google","mawi","mawi_flow","nasdaq","ripe","alibaba"]:
        p=base/"arrays"/(name+".json")
        m=json.loads(p.read_bytes())
        k=m["dataset_id"].removesuffix(":flow")
        assert len(cat[cat.record_id==k])==1
        if name!="mawi_flow":
            assert not cat.loc[cat.record_id.eq(k),"events"].notna().any()
            cat.loc[cat.record_id.eq(k),"events"]=m["events"]
        arr.append(dict(record_id=k,view=name,events=m["events"],counted=name!="mawi_flow",
            duration_s=m["span_ticks"]/m["ticks_per_second"],distinct_times=m["distinct_timestamps"],
            max_gap_s=m["max_gap_ticks"]/m["ticks_per_second"],id_range=m["node_count_including_dense_id_range"],
            timestamp_origin=m["time_origin"],ticks_per_second=m["ticks_per_second"],unit=m["eventization"]))
    rows.append(compute("elapsed_time_additions",cat))
    assert rows[-1]["nonredundant"]-rows[0]["nonredundant"]==sum(a["events"] for a in arr if a["counted"])
    sol=json.loads((base/"sol_True/validation.json").read_bytes())
    cat.loc[cat.record_id.eq("rescan:figshare-solana"),"events"]=sol["events"]
    rows.append(compute("including_successful_SOL_slots",cat))
    assert rows[-1]["nonredundant"]-rows[-2]["nonredundant"]==214567398
    for name,records in [("inventory",rows),("event_streams",arr)]:
        d=pd.DataFrame(records)
        d.to_csv(out/(name+".csv"),index=False,lineterminator="\n")
        d.to_parquet(out/(name+".parquet"),index=False)
        print(d.to_string(index=False))

if __name__=="__main__":
    run(*map(Path,sys.argv[1:]))
