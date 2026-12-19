"""Audit four separate quantum deposits. Preserve measurements, never infer SI contacts."""
import io,json,sys,zipfile
from collections import Counter
from pathlib import Path
import h5py
import numpy as np
import pandas as pd
import pyarrow as pa
import pyarrow.parquet as pq


def summarize(raw,out):
    root=raw/"Quantum_network_experiments"
    out.mkdir(exist_ok=True,parents=True)
    inventory=[]
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        item=dict(folder=p.parent.name,asset=p.name,bytes=p.stat().st_size)
        if zipfile.is_zipfile(p):
            with zipfile.ZipFile(p) as z:
                item.update(members=len(z.namelist()),types=dict(Counter(Path(m).suffix for m in z.namelist())))
                if p.parent.name.startswith("metropolitan"):
                    with zipfile.ZipFile(io.BytesIO(z.read(z.namelist()[0]))) as inner:
                        tables=[]
                        for name in inner.namelist():
                            if name.endswith(".h5"):
                                with h5py.File(io.BytesIO(inner.read(name))) as h:
                                    def inspect(key,obj):
                                        if isinstance(obj,h5py.Dataset):
                                            tables.append((name,key,list(obj.shape)))
                                    h.visititems(inspect)
                        item["hdf5"]=tables
                if "multinode" in p.parent.name:
                    item["csv_fields"]={m:next((s for s in z.read(m).decode(errors="replace").splitlines()
                          if s and not s.startswith("#")),"") for m in z.namelist() if m.endswith(".csv")}
        inventory.append(item)
    (out/"inventory.json").write_text(json.dumps(inventory,indent=2))
    rows=[]
    with zipfile.ZipFile(next(root.rglob("Entanglement.zip"))) as z:
        fidelity=np.loadtxt(io.BytesIO(z.read("Entanglement/fidelities.txt")),skiprows=1)
        df=pd.DataFrame(fidelity,columns=["drift_seconds","without_background","reported_error_without",
                                          "with_background","reported_error_with"])
        df.to_csv(out/"fidelity.csv",index=False)
        for name in sorted(z.namelist()):
            if not name.endswith(".t2"):
                continue
            # PicoHarp T2 as documented in the archive notes, each file has its own origin.
            counts=Counter()
            last=None
            wraps=0
            backwards=0
            words=0
            with z.open(name) as stream:
                while block:=stream.read(4<<20):
                    values=np.frombuffer(block,dtype="<u4")
                    channel=values>>28
                    ticks=values&0xfffffff
                    overflow=(channel==15)&((ticks&15)==0)
                    hits=(channel==0)|(channel==1)
                    expanded=(np.cumsum(overflow,dtype=np.int64)+wraps)*210698240+ticks
                    times=expanded[hits]
                    if len(times):
                        backwards+=np.count_nonzero(np.diff(times,prepend=last if last is not None else times[0])<0)
                        last=int(times[-1])
                    words+=len(values)
                    wraps+=int(np.sum(overflow))
                    counts.update({int(k):int(v) for k,v in enumerate(np.bincount(channel)) if v})
            assert words*4==z.getinfo(name).file_size
            rows.append(dict(file=name,words=words,channel0=counts[0],channel1=counts[1],
                        overflows=wraps,other=words-counts[0]-counts[1]-wraps,backwards=backwards))
    df=pd.DataFrame(rows)
    pq.write_table(pa.Table.from_pandas(df,preserve_index=False),out/"tags.parquet")
    print(len(df),df.sum(numeric_only=True))


if __name__=="__main__":
    summarize(Path(sys.argv[1]),Path(sys.argv[2]))
