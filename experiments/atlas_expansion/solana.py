"""One slot-indexed observation per SOL transfer instruction. No conversion to physical time."""
from project import connect,copy
import os,sys,json
from pathlib import Path
import numpy as np
import pyarrow.parquet as pq
import pyarrow as pa
os.chdir(sys.argv[1])
db=connect("4GB")
for flag,n,zero,N in [("True",214567398,16460982,58766579),("False",55545780,776072,3149191)]:
    out=Path("sol_"+flag)
    out.mkdir(exist_ok=True)
    # Maintain the original file and row locator. Reject a hash collision before building IDs.
    for p in sorted(Path("solana").glob("*.parquet")):
        copy(db,f"""select slot,file_row_number as ord,hash(field1) a,hash(field2) b,cast(field3 as ubigint) amount
        from read_parquet('{p.as_posix()}',file_row_number=true) where code='l' and flag='{flag}'""",out/p.name)
    check=db.execute(f"""select count(*),countif(amount=0),countif(a=b),min(slot),max(slot),count(distinct slot)
        from '{out.as_posix()}/*.parquet'""").fetchone()
    print("flag",flag,check,flush=True)
    assert check[:2]==(n,zero)
    path=out/"nodes"/"index.parquet"
    copy(db,f"""select h,min(id) account,count(distinct id) multiplicity from (
        select hash(field1) h,field1 id from 'solana/*.parquet' where code='l' and flag='{flag}' union all
        select hash(field2) h,field2 id from 'solana/*.parquet' where code='l' and flag='{flag}')
        group by h order by h""",path)
    v=pq.read_table(path,columns=["h","multiplicity"])
    ids=v["h"].to_numpy()
    assert np.all(v["multiplicity"].to_numpy()==1) and np.all(ids[1:]>ids[:-1])
    assert len(ids)==N, (len(ids),N)
    target=out/"ordered"
    target.mkdir(exist_ok=True)
    for p in sorted(out.glob("*.parquet")):
        dest=target/p.name
        if dest.exists():continue
        t=pq.read_table(p).sort_by([("slot","ascending"),("ord","ascending")])
        for k,c in [("a","src"),("b","dst")]:
            x=t[k].to_numpy()
            code=np.searchsorted(ids,x)
            assert np.all(ids[code]==x)
            t=t.append_column(c,pa.array(code.astype("int32")))
        tmp=dest.with_suffix(".part")
        pq.write_table(t.drop(["a","b"]),tmp,compression="zstd")
        tmp.replace(dest)
    (out/"validation.json").write_text(json.dumps(dict(success=flag=="True",nodes=len(ids),events=n,
         zero_amount=zero,self_transfers=check[2],first_slot=check[3],last_slot=check[4],distinct_slots=check[5],
         time_unit="slot",status="ordered only",representation="SOL transfer instruction")))
    print("done",flag,flush=True)
