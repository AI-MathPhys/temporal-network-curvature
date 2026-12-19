"""Build stable private event streams. Run in the private expansion directory."""
import argparse
import json
import os
from pathlib import Path
import duckdb
import numpy as np
import pyarrow.parquet as pq


def connect(memory="5GB"):
    db=duckdb.connect(config={"threads":2,"memory_limit":memory})
    db.execute(f"SET temp_directory='scratch-{os.getpid()}'")
    db.execute("SET preserve_insertion_order=false")
    return db


def copy(db,query,path):
    p=Path(path)
    if p.exists():
        return
    tmp=p.with_suffix(".partial")
    p.parent.mkdir(parents=True,exist_ok=True)
    db.execute(f"COPY ({query}) TO '{tmp.as_posix()}' (FORMAT parquet, COMPRESSION zstd, ROW_GROUP_SIZE 250000)")
    pq.ParquetFile(tmp)
    tmp.replace(p)
    print(p,flush=True)


def google(db):
    # Preserve the event log, including machine-less terminations. 0 is the
    # initial state and UINT64_MAX is an end marker, neither a fresh schedule.
    if not Path("google_lifecycle").exists() or not Path("google_lifecycle/complete").exists():
        if len(list(Path("task_events").glob("*.parquet")))!=500:
            raise ValueError("Missing task partitions")
        db.execute("""COPY (
            SELECT cast(timestamp AS BIGINT) ts, job_id, task_index, machine_id, event_type,
                   cast(regexp_extract(filename,'part-(\\d+)',1) as integer) part,
                   file_row_number ord, job_id%32 bucket
            FROM read_parquet('task_events/*.parquet',filename=true,file_row_number=true,union_by_name=true)
            WHERE timestamp>0 AND timestamp<9223372036854775807 AND event_type BETWEEN 1 AND 6)
            TO 'google_lifecycle' (FORMAT parquet, COMPRESSION zstd, PARTITION_BY (bucket), OVERWRITE_OR_IGNORE)""")
        Path("google_lifecycle/complete").touch()
    for k in range(32):
        copy(db,f"""WITH signals AS (
              SELECT *, lead(ts) over w next_ts, lead(event_type) over w term,
                     lead(machine_id) over w endpoint
              FROM read_parquet('google_lifecycle/bucket={k}/*.parquet')
              WINDOW w AS (PARTITION BY job_id,task_index ORDER BY ts,part,ord))
            SELECT ts, machine_id,job_id,task_index,part,ord,term,
                   CASE WHEN term BETWEEN 2 AND 6 AND endpoint=machine_id THEN next_ts-ts END duration_us
            FROM signals WHERE event_type=1 AND machine_id IS NOT NULL""",f"scheduled/{k}.parquet")
    copy(db,"""WITH codes AS (
        SELECT *,dense_rank() over(order by machine_id)-1 src,
                 dense_rank() over(order by job_id,task_index)-1 task
        FROM read_parquet('scheduled/*.parquet'))
        SELECT ts,src,task+max(src) over()+1 dst,duration_us,term,job_id,part,ord
        FROM codes ORDER BY ts,part,ord""","events/google.parquet")


def alibaba(db):
    # Each archive is a successive five-minute interval. Use the caller-side
    # record for HTTP/RPC, avoiding the negative callee response-time mirror.
    files=sorted(Path("alibaba").glob("*.parquet"),key=lambda p:int(p.stem.split("_")[-1]))
    assert len(files)==145
    for f in files:
        k=int(f.stem.split("_")[-1])
        copy(db,f"""SELECT timestamp ts,um,dm,
                 try_cast(rt AS BIGINT) duration_ms,row_id ord
            FROM '{f.as_posix()}' WHERE length(um)=64 AND length(dm)=64
            AND um<>dm AND try_cast(rt AS BIGINT)>=0
            AND lower(rpctype) IN ('http','rpc','mc','db')
            QUALIFY row_number() over(partition by hash(traceid,rpcid,um,dm) order by timestamp,row_id)=1
            ORDER BY timestamp,row_id""",f"calls/{k:03d}.parquet")
    copy(db,"""SELECT id,row_number() over(order by id)-1 code FROM (
        SELECT DISTINCT um id FROM 'calls/*.parquet' UNION SELECT DISTINCT dm id FROM 'calls/*.parquet')""",
        "service_ids.parquet")
    for f in sorted(Path("calls").glob("*.parquet")):
        copy(db,f"""SELECT ts,a.code src,b.code dst, duration_ms,ord FROM '{f.as_posix()}' t
            JOIN 'service_ids.parquet' a ON a.id=t.um JOIN 'service_ids.parquet' b ON b.id=t.dm
            ORDER BY ts,ord""","events/alibaba/"+f.name)


def mawi(db):
    # Assign a common endpoint dictionary. Byte strings are the *already*
    # anonymized addresses as captured. IP version separates address spaces.
    copy(db,"""SELECT ip,addr,row_number() over(order by ip,addr)-1 id FROM (
        SELECT DISTINCT ip,addr1 addr FROM 'mawi/*.parquet' UNION
        SELECT DISTINCT ip,addr2 addr FROM 'mawi/*.parquet')""","endpoints.parquet")
    for path in sorted(Path("mawi").glob("*.parquet")):
        copy(db,f"""SELECT t.ts,s.id src,d.id dst,ordinal,wire,proto,port1,port2,ports,flags,seq
            FROM '{path.as_posix()}' t JOIN 'endpoints.parquet' s ON t.ip=s.ip AND t.addr1=s.addr
            JOIN 'endpoints.parquet' d ON t.ip=d.ip AND t.addr2=d.addr WHERE s.id<>d.id
            ORDER BY ts,ordinal""","events/mawi/"+path.name)
    copy(db,"""WITH lagged AS (
      SELECT *,lag(ts) OVER w prior FROM 'events/mawi/*.parquet' WHERE ports=1
      WINDOW w AS (PARTITION BY proto,src,dst,port1,port2 ORDER BY ts,ordinal))
      SELECT ts,src,dst,ordinal,proto,port1,port2 FROM lagged
      WHERE prior IS NULL OR ts-prior>30000000 ORDER BY ts,ordinal""","events/mawi_flow.parquet")


def nasdaq(db):
    # Each live order is its own object. No inference about trader identity.
    import pyarrow as pa
    import pyarrow.compute as pc
    info=json.loads(Path("nasdaq.bin.json").read_text())
    files=sorted(Path("nasdaq").glob("*.parquet"))
    assert sum(pq.ParquetFile(p).metadata.num_rows for p in files)==info["kept"]
    orders=np.zeros(308631073,dtype=np.uint32)
    stocks=np.zeros(65536,dtype=np.uint32)
    adds=0
    for path in files:
        x=pq.read_table(path,columns=["stock","orderid","age"])
        valid=x["age"].to_numpy()>=0
        idx=x["orderid"].to_numpy()[valid]
        orders[idx]=1
        stocks[x["stock"].to_numpy()[valid]]=1
    assert orders.sum()==info["A"]+info["F"]+info["U"]
    np.cumsum(stocks,out=stocks)
    np.cumsum(orders,out=orders)
    for path in files:
        dst=Path("events/nasdaq")/path.name
        if dst.exists():
            continue
        dst.parent.mkdir(exist_ok=True,parents=True)
        tab=pq.read_table(path,columns=["ts","stock","orderid","age","ordinal"])
        tab=tab.filter(pc.greater_equal(tab["age"],0))
        out=pa.table(dict(ts=tab["ts"],src=stocks[tab["stock"].to_numpy()]-1,
                     dst=orders[tab["orderid"].to_numpy()]+stocks[-1]-1,ordinal=tab["ordinal"]))
        tmp=dst.with_suffix(".partial")
        pq.write_table(out,tmp,compression="zstd")
        tmp.replace(dst)


def parquet_paths(name):
    root=Path("events")/name
    files=sorted(root.glob("*.parquet")) if root.is_dir() else [root.with_suffix(".parquet")]
    if name!="mawi":
        return files
    # An out-of-order packet can straddle two file boundaries. Use a
    # stable secondary order and never rewrite the input packet table.
    groups=[]
    for f in files:
        p=pq.ParquetFile(f)
        ix=p.schema.names.index("ts")
        stats=[p.metadata.row_group(i).column(ix).statistics for i in range(p.num_row_groups)]
        lo,hi=min(s.min for s in stats),max(s.max for s in stats)
        if groups and lo<=groups[-1][0]:
            groups[-1][1].append(f)
            groups[-1][0]=max(hi,groups[-1][0])
        else:
            groups.append([hi,[f]])
    result=[]
    for _,paths in groups:
        if len(paths)==1:
            result.append(paths[0])
        else:
            target=Path("reordered")/paths[0].name
            db=connect("2GB")
            copy(db,f"SELECT * FROM read_parquet({[p.as_posix() for p in paths]}) ORDER BY ts,ordinal",target)
            db.close()
            result.append(target)
    return result


def materialize(name,unit,bipartite,meaning,did):
    files=parquet_paths(name)
    n=sum(pq.ParquetFile(p).metadata.num_rows for p in files)
    tmp=Path("buffers")/name
    tmp.mkdir(exist_ok=True,parents=True)
    arrays={k:np.memmap(tmp/k,mode="w+",dtype=d,shape=(n,)) for k,d in
            (("time","f8"),("src","i8"),("dst","i8"),("weight","f8"),("end","f8"),("layer","i4"),("phase","i2"))}
    start=prev=None
    count=ties=nodes=0
    maxgap=0
    for path in files:
        pf=pq.ParquetFile(path)
        duration=next((k for k in pf.schema.names if k.startswith("duration_")),None)
        for batch in pf.iter_batches(250000,columns=["ts","src","dst"]+([duration] if duration else [])):
            t,s,d=[batch.column(i).to_numpy() for i in range(3)]
            if start is None:
                start=int(t[0])
            gaps=np.diff(t,prepend=prev if prev is not None else t[0])
            if gaps.min()<0:
                raise ValueError(f"{path}: clock inversion {prev} {t[0]}")
            ties+=int(np.count_nonzero(gaps==0))
            maxgap=max(maxgap,int(gaps.max()))
            prev=int(t[-1])
            sl=slice(count,count+len(t))
            arrays["time"][sl]=(t-start)/unit
            arrays["src"][sl]=s
            arrays["dst"][sl]=d
            arrays["weight"][sl]=1
            arrays["layer"][sl]=0
            arrays["phase"][sl]=0
            arrays["end"][sl]=((t-start)+batch.column(3).to_numpy(zero_copy_only=False))/unit if duration else np.nan
            nodes=max(nodes,int(max(s.max(),d.max()))+1)
            count+=len(t)
    assert count==n
    metadata=dict(dataset_id=did,event_encoding="dyadic",event_class="native_event",time_unit="seconds",
                  node_count_including_dense_id_range=nodes,directed=True,bipartite=bipartite,eventization=meaning,
                  time_origin=start,ticks_per_second=unit,events=n,span_ticks=prev-start,
                  distinct_timestamps=n-ties+1,max_gap_ticks=maxgap)
    Path("arrays").mkdir(exist_ok=True)
    dest=Path("arrays")/(name+".npz")
    partial=dest.with_suffix(".part")
    with partial.open("wb") as stream:
        np.savez(stream,**arrays,node_external_id=np.array([],dtype="U1"),event_ptr=np.array([],dtype="i8"),
            event_nodes=np.array([],dtype="i8"),event_roles=np.array([],dtype="i1"),layer_labels=np.array(["native"]),
            phase_labels=np.array(["observed"]),metadata_json=np.array(json.dumps(metadata)))
    partial.replace(dest)
    dest.with_suffix(".json").write_text(json.dumps(metadata,indent=2))
    print(metadata,flush=True)
    for k in list(arrays):
        arrays[k].flush()
        del arrays[k]
        (tmp/k).unlink()


SPECS={
 "google":(1000000,True,"Machine to task at schedule time","google:clusterdata-2011-scheduler-events"),
 "alibaba":(1000,False,"Identifiable caller to downstream service","alibaba:microservices-v2021-callgraphs"),
 "nasdaq":(10**9,True,"Stock to linked order lifecycle message","nasdaq:totalview-itch-2019-12-30"),
 "mawi":(10**6,False,"Directed captured IP packet","mawi:traffic-archive"),
 "mawi_flow":(10**6,False,"Directed TCP or UDP flow start after >30s idle","mawi:traffic-archive:flow"),
 "ripe":(10**6,True,"Observed BGP update from peer to RRC00","routing:ripe-ris")}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("root",type=Path)
    ap.add_argument("kind",choices=SPECS)
    ap.add_argument("--array-only",action="store_true")
    ap.add_argument("--memory",default="5GB")
    args=ap.parse_args()
    os.chdir(args.root)
    if not args.array_only:
        db=connect(args.memory)
        globals()[args.kind](db)
        db.close()
    materialize(args.kind,*SPECS[args.kind])
    if args.kind=="mawi":
        materialize("mawi_flow",*SPECS["mawi_flow"])
