"""Stream original CSV partitions to private Parquet. Preserve source order and all fields."""
import argparse
import gzip
import io
import json
import tarfile
import zipfile
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor, as_completed
import pyarrow as pa
import pyarrow.csv as csv
import pyarrow.parquet as pq

FIELDS={
 "alibaba":"row_id traceid timestamp rpcid um rpctype dm interface rt",
 "solana":"slot field1 field2 field3 flag code",
 "job_events":"timestamp missing job_id event_type user_id scheduling_class job_name logical_job_name",
 "machine_events":"timestamp machine_id event_type platform cpu memory",
 "task_events":"timestamp missing job_id task_index machine_id event_type user_id scheduling_class priority cpu memory disk constraint_flag"}
NUM=set("row_id timestamp slot job_id event_type machine_id task_index".split())


def write_stream(stream,kind,dst):
    fields=FIELDS[kind].split()
    if kind=="alibaba":
        if stream.readline().decode().strip()!=",traceid,timestamp,rpcid,um,rpctype,dm,interface,rt":
            raise ValueError("Unrecognized Alibaba header")
    schema=pa.schema([(k,pa.uint64() if k=="timestamp" and kind=="task_events" and "00499-" in dst.name else
                       pa.int64() if k in NUM else pa.string()) for k in fields])
    rejects={}
    def reject(row):
        if kind!="solana":
            return "error"
        reason="unexpected_field_count_"+str(row.actual_columns)
        rejects[reason]=rejects.get(reason,0)+1
        return "skip"
    reader=csv.open_csv(stream,read_options=csv.ReadOptions(column_names=fields,block_size=8<<20,use_threads=False),
        parse_options=csv.ParseOptions(invalid_row_handler=reject),
        convert_options=csv.ConvertOptions(column_types=schema))
    tmp=dst.with_suffix(".tmp")
    count=0
    with pq.ParquetWriter(tmp,schema,compression="zstd",compression_level=1,write_statistics=True) as writer:
        for batch in reader:
            writer.write_batch(batch)
            count+=batch.num_rows
    assert pq.ParquetFile(tmp).metadata.num_rows==count
    if rejects:
        dst.with_suffix(".rejects.json").write_text(json.dumps(rejects))
    tmp.replace(dst)
    return count


class SolanaRows(io.RawIOBase):
    """Five-column x records lack the fourth field. Preserve code, flag and slot."""
    def __init__(self,source):
        self.source=source
        self.pending=b""

    def readable(self):
        return True

    def readinto(self,buf):
        if not self.pending:
            data=self.source.read(4<<20)
            if not data:
                return 0
            if not data.endswith(b"\n"):
                data+=self.source.readline()
            for flag in (b"True",b"False"):
                data=data.replace(b","+flag+b",x\r\n",b",,"+flag+b",x\r\n")
                data=data.replace(b","+flag+b",x\n",b",,"+flag+b",x\n")
            self.pending=data
        n=min(len(self.pending),len(buf))
        buf[:n]=self.pending[:n]
        self.pending=self.pending[n:]
        return n


def run(task):
    path,kind,name,dst=task
    dst.parent.mkdir(exist_ok=True,parents=True)
    if dst.exists():
        return pq.ParquetFile(dst).metadata.num_rows
    if kind=="alibaba":
        with tarfile.open(path,"r|gz",bufsize=1<<20) as z:
            m=z.next()
            assert m.isfile() and Path(m.name).name==name
            return write_stream(z.extractfile(m),kind,dst)
    if kind=="solana":
        with zipfile.ZipFile(path) as z,z.open(name) as f:
            return write_stream(io.BufferedReader(SolanaRows(f),buffer_size=1<<20),kind,dst)
    with gzip.open(path,"rb") as f:
        return write_stream(f,kind,dst)


def enumerate_tasks(raw,out,kind):
    if kind=="solana":
        path,=(raw/"Figshare_Solana").rglob("solana-data-and-results.zip")
        with zipfile.ZipFile(path) as z:
            for name in sorted(z.namelist()):
                if name.startswith("solana-data/") and name.endswith(".csv"):
                    yield path,kind,name,out/kind/(Path(name).stem+".parquet")
    elif kind=="alibaba":
        for p in sorted((raw/"Alibaba_Cluster_Trace").rglob("MSCallGraph_*.tar.gz")):
            stem=p.name.split(".")[0]
            yield p,kind,stem+".csv",out/kind/(stem+".parquet")
    else:
        for p in sorted((raw/"Google_Cluster_Data").rglob("*.csv.gz")):
            k=p.parent.name
            yield p,k,p.name,out/k/(p.name.split(".")[0]+".parquet")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--raw",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--workers",type=int,default=3)
    ap.add_argument("kind",choices=["alibaba","solana","google"])
    args=ap.parse_args()
    tasks=list(enumerate_tasks(args.raw,args.out,args.kind))
    assert len(tasks)=={"alibaba":145,"solana":26,"google":1001}[args.kind]
    total=0
    errors=[]
    with ProcessPoolExecutor(args.workers) as pool:
        futures={pool.submit(run,t):t for t in tasks}
        for i,f in enumerate(as_completed(futures),1):
            try:
                total+=f.result()
            except Exception as ex:
                errors.append((futures[f][2],str(ex)))
                if len(errors)<3:
                    print(errors[-1],flush=True)
            if i%10==0:
                print(i,total,flush=True)
    (args.out/(args.kind+".json")).write_text(json.dumps(dict(records=total,partitions=len(tasks),errors=errors),indent=2))
    if errors:
        raise RuntimeError(f"{len(errors)} partitions failed")
    print("complete",total)


if __name__=="__main__":
    main()
