"""Private MRT observations. One directed event per nonempty RRC00 UPDATE."""
import json
import os
from pathlib import Path
from collections import Counter
import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq
from numba import njit
from project import connect,copy,materialize,SPECS

@njit(cache=True)
def records(b,n):
    ix=np.empty(n,np.int64)
    offset=np.zeros(n+1,np.int32)
    x=0
    for i in range(n):
        assert x+48<=len(b)
        ix[i]=x
        size=int(b[x+46])+256*int(b[x+47])
        offset[i+1]=offset[i]+size
        x+=48+size
    assert x==len(b)
    paths=np.empty(offset[-1],np.uint8)
    for i in range(n):
        for k in range(offset[i+1]-offset[i]):
            paths[offset[i]+k]=b[ix[i]+48+k]
    return ix,offset,paths


def parse(p,dst,n):
    raw=np.fromfile(p,dtype=np.uint8)
    ix,offset,paths=records(raw,n)
    d={}
    for key,off,size in [("ts",0,8),("ord",8,8),("peer",16,4),("ip",20,1),
                         ("ann",37,4),("wd",41,4),("width",45,1)]:
        buf=raw[(ix+off)[:,None]+np.arange(size)]
        d[key]=pa.array(buf.view("<u"+str(size)).ravel())
    addr=raw[(ix+21)[:,None]+np.arange(16)]
    d["addr"]=pa.Array.from_buffers(pa.binary(16),n,[None,pa.py_buffer(addr)])
    d["path_bytes"]=pa.Array.from_buffers(pa.binary(),n,[None,pa.py_buffer(offset),pa.py_buffer(paths)])
    tmp=dst.with_suffix(".partial")
    pq.write_table(pa.table(d),tmp,compression="zstd")
    tmp.replace(dst)


def main(root):
    os.chdir(root)
    files=sorted(Path("mrt").glob("*.bin"))
    assert len(files)==288
    check=Counter()
    Path("routing").mkdir(exist_ok=True)
    for p in files:
        counts=json.loads(p.with_suffix(".bin.json").read_text())
        check.update(counts)
        dst=Path("routing")/(p.stem+".parquet")
        if not dst.exists():
            parse(p,dst,counts["updates"])
    assert sum(v for k,v in check.items() if k not in ("raw","microsecond"))==check["raw"]
    Path("ripe.json").write_text(json.dumps(check))
    db=connect("3GB")
    copy(db,"""SELECT ts,dense_rank() over(order by peer,ip,addr) src,0::bigint dst,
        ann,wd,ord,filename FROM read_parquet('routing/*.parquet',filename=true)
        ORDER BY ts,filename,ord""","events/ripe.parquet")
    db.close()
    materialize("ripe",*SPECS["ripe"])


if __name__=="__main__":
    import sys
    main(sys.argv[1])
