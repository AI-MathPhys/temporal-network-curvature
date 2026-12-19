"""Connect retained RPCs through verified same-trace parent IDs, including file boundaries."""
import os,sys
from pathlib import Path
import duckdb
from project import connect,copy
import pandas as pd
os.chdir(sys.argv[1])
db=connect("3500MB")
# A record locator is the original partition number and source ordinal.
# Only expose the parent when its called service equals the child's calling service.
# Hashes decide colocation and never replace string-valued identities here.
if not Path("chains/staged").exists():
    Path("chains").mkdir(exist_ok=True)
    for k in range(145):
        p=Path(f"chains/part{k}")
        if (p/"ok").exists():continue
        db.execute(f"""copy (select traceid,rpcid,regexp_replace(rpcid,'[.][^.]*$','') parent_id,
           a.code caller,b.code callee,ts,ord,{k}::smallint part,hash(traceid)%32 bucket
           from 'calls/{k:03d}.parquet' c join 'alibaba/MSCallGraph_{k}.parquet' t
           on c.ord=t.row_id and c.ts=t.timestamp and c.um=t.um and c.dm=t.dm
           join 'service_ids.parquet' a on a.id=c.um join 'service_ids.parquet' b on b.id=c.dm)
           to '{p.as_posix()}' (format parquet, compression zstd,partition_by(bucket),overwrite_or_ignore)""")
        (p/"ok").touch()
        if k%10==0:print("staged",k,flush=True)
    Path("chains/staged").touch()
rows=[]
for bucket in range(32):
    src=f"chains/part*/bucket={bucket}/*.parquet"
    target=f"parents/{bucket}.parquet"
    copy(db,f"""with lookup as (select traceid,rpcid,callee,count(*) n,first(part) part,first(ord) ord,first(ts) ts
        from '{src}' group by all)
        select t.part,t.ord,t.ts,t.caller,t.callee,t.traceid,t.rpcid,t.parent_id,
        case when l.n=1 then l.part end parent_part,case when l.n=1 then l.ord end parent_ord,
        case when l.n=1 then t.ts-l.ts end dt_ms,
        case when t.parent_id=t.rpcid then 'root' when l.n=1 then 'linked' when l.n>1 then 'ambiguous' else 'absent' end state
        from '{src}' t left join lookup l on t.traceid=l.traceid and t.parent_id=l.rpcid and t.caller=l.callee
        and t.parent_id<>t.rpcid""",target)
    stats=db.execute(f"""with refs as (select parent_part,parent_ord,count(*) fanout from '{target}'
         where state='linked' group by all)
         select count(*) parents,countif(fanout>1) branching,max(fanout) peak_fanout from refs""").df()
    arms=db.execute(f"""select count(*) calls,countif(state='linked') linked,countif(state='ambiguous') ambiguous,
         countif(state='absent') missing_parent,countif(state='root') roots,
         countif(parent_part<>part) cross_partition,countif(dt_ms<0) negative_lag
         from '{target}'""").df()
    rows.append(pd.concat([stats,arms],axis=1))
    print("resolved",bucket,flush=True)
df=pd.concat(rows,ignore_index=True)
assert df.calls.sum()==538644279
agg=df.sum().to_frame().T
agg["peak_fanout"]=df.peak_fanout.max()
agg.astype("int64").to_csv("checks/chains.csv",index=False)
print(agg.to_string(index=False))
