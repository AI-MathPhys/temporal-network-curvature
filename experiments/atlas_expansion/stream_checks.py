"""Check NPZ storage, event order, IDs and decoder row totals without loading a whole shard."""
import hashlib,json,sys,zipfile
import numpy as np
import pyarrow.parquet as pq
from pathlib import Path
import csv
base=Path(sys.argv[1])
results=[]
for name in ["google","nasdaq","mawi","mawi_flow","ripe","alibaba"]:
    f=base/"arrays"/(name+".npz")
    meta=json.loads(f.with_suffix(".json").read_text())
    p=base/"events"/name
    tables=sorted(p.glob("*.parquet")) if p.is_dir() else [p.with_suffix(".parquet")]
    n=sum(pq.ParquetFile(t).metadata.num_rows for t in tables)
    assert n==meta["events"]
    count=0
    equal=0
    used=np.zeros(meta["node_count_including_dense_id_range"],dtype=bool)
    prev=-np.inf
    with zipfile.ZipFile(f) as z:
        streams=[]
        for k in ("time","src","dst"):
            rd=z.open(k+".npy")
            v=np.lib.format.read_magic(rd)
            shp,_,dtype={(1,0):np.lib.format.read_array_header_1_0,(2,0):np.lib.format.read_array_header_2_0}[v](rd)
            assert shp==(n,) and dtype.itemsize==8
            streams.append((rd,dtype))
        while count<n:
            need=min(250000,n-count)
            t,s,d=[np.frombuffer(rd.read(need*8),dtype=dt) for rd,dt in streams]
            assert len(t)==len(s)==len(d)==need
            assert t[0]>=prev and (np.diff(t)>=0).all() and np.all(np.isfinite(t))
            assert min(s.min(),d.min())>=0 and (s!=d).all()
            used[s]=True
            used[d]=True
            equal+=int(np.count_nonzero(np.diff(t,prepend=prev)==0))
            count+=len(t)
            prev=t[-1]
        assert n-equal==meta["distinct_timestamps"]
        assert abs(prev-meta["span_ticks"]/meta["ticks_per_second"])<1e-9
        assert all(rd.read(1)==b"" for rd,_ in streams)
    with f.open("rb") as src:
        sha=hashlib.file_digest(src,"sha256").hexdigest()
    row=[name,n,int(used.sum()),equal,sha]
    print(row,flush=True)
    results.append(row)
with (base/"checks/arrays.csv").open("w",newline="") as f:
    writer=csv.writer(f)
    writer.writerow(["stream","events","active_nodes","tied_records","private_npz_sha256"])
    writer.writerows(results)
