"""Convert validated binary records to restartable ordered Parquet partitions."""
import argparse,json
from pathlib import Path
import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq

LAYOUT={
 "mawi":[("ts","<i8"),("wire","<u4"),("ip","u1"),("proto","u1"),("addr1","V16"),("addr2","V16"),
         ("port1","<u2"),("port2","<u2"),("ports","u1"),("flags","u1"),("seq","<u4")],
 "nasdaq":[("ts","<i8"),("ordinal","<i8"),("stock","<u2"),("code","S1"),("orderid","<u8"),("oldid","<u8"),
           ("matchid","<u8"),("qty","<u8"),("remaining","<u4"),("price","<u4"),("side","u1"),("age","<i8")]}


def convert(root,kind):
    src=root/(kind+".bin")
    info=json.loads(src.with_suffix(".bin.json").read_text())
    dtype=np.dtype(LAYOUT[kind])
    assert src.stat().st_size==dtype.itemsize*info["kept"]
    dst=root/kind
    dst.mkdir(exist_ok=True)
    with src.open("rb") as f:
        i=0
        while i<info["kept"]:
            count=min(2_000_000,info["kept"]-i)
            path=dst/f"p{i:012d}.parquet"
            if path.exists():
                assert pq.ParquetFile(path).metadata.num_rows==count
                f.seek(count*dtype.itemsize,1)
            else:
                batch=np.fromfile(f,dtype=dtype,count=count)
                cols={}
                for key in dtype.names:
                    raw=batch[key].copy()
                    if raw.dtype.kind=="V":
                        cols[key]=pa.Array.from_buffers(pa.binary(16),len(raw),[None,pa.py_buffer(raw)])
                    elif key=="code":
                        cols[key]=pa.array(raw).cast(pa.string())
                    else:
                        cols[key]=pa.array(raw)
                if kind=="mawi":
                    cols["ordinal"]=pa.array(np.arange(i,i+count,dtype=np.int64))
                tmp=path.with_suffix(".tmp")
                pq.write_table(pa.table(cols),tmp,compression="zstd",compression_level=1,row_group_size=250000)
                tmp.replace(path)
            i+=count
            if i%20000000==0:print(kind,i,flush=True)
    print(kind,i,"complete")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("root",type=Path)
    ap.add_argument("kind",choices=LAYOUT)
    opts=ap.parse_args()
    convert(opts.root,opts.kind)
