"""Independent checks against selected upstream rows. No source identifiers exported."""
import csv,gzip,io,struct,sys,tarfile,zipfile
from pathlib import Path
import pyarrow.parquet as pq
raw,cache=map(Path,sys.argv[1:])
rows=[]
def sample(table):
    return next(pq.ParquetFile(sorted((cache/table).glob("*.parquet"))[0]).iter_batches(64)).to_pylist()

def check(table,fields,source,skip=0):
    data=sample(table)
    for _ in range(skip):next(source)
    for item in data:
        row=next(source)
        assert all(str(item[k] if item[k]!=None else "")==row[index] for k,index in fields.items()),table
    rows.append((table,len(data),"selected original fields agree"))

with gzip.open(next((raw/"Google_Cluster_Data").rglob("task_events/part-00000*.csv.gz")),"rt") as f:
    check("task_events",dict(timestamp=0,job_id=2,task_index=3,machine_id=4,event_type=5),csv.reader(f))
with tarfile.open(next((raw/"Alibaba_Cluster_Trace").rglob("MSCallGraph_0.tar.gz")),"r|gz") as z:
    f=z.extractfile(next(m for m in z if m.name.endswith(".csv")))
    check("alibaba",dict(traceid=1,timestamp=2,rpcid=3,um=4,rpctype=5,dm=6,rt=8),csv.reader(line.decode() for line in f),1)
with zipfile.ZipFile(next((raw/"Figshare_Solana").rglob("solana-data-and-results.zip"))) as z:
    check("solana",dict(slot=0,field1=1,field2=2,flag=-2,code=-1),
        csv.reader(io.TextIOWrapper(z.open(next(n for n in z.namelist() if n.endswith("/230000000.csv") and n.startswith("solana-data/"))))))
with gzip.open(next(raw.rglob("12302019.NASDAQ_ITCH50.gz")),"rb") as f:
    pos=0
    for item in sample("nasdaq"):
        while pos<item["ordinal"]:
            buf=f.read(int.from_bytes(f.read(2),"big"))
            pos+=1
        assert chr(buf[0])==item["code"]
        assert int.from_bytes(buf[1:3],"big")==item["stock"]
        assert int.from_bytes(buf[5:11],"big")==item["ts"]
        if item["code"] in "AFEDXC":assert int.from_bytes(buf[11:19],"big")==item["orderid"]
    rows.append(("nasdaq",64,"message position, time, symbol code and order reference agree"))
with gzip.open(next(raw.rglob("202409011400.pcap.gz")),"rb") as f:
    _,_,_,_,_,snap,link=struct.unpack("<IHHIIII",f.read(24))
    assert link==1
    for item in sample("mawi"):
        while True:
            sec,us,size,wire=struct.unpack("<IIII",f.read(16))
            buf=f.read(size)
            if size<=snap and size>=34 and buf[12:14] in (b"\x08\x00",b"\x86\xdd"):break
        assert (sec*10**6+us,wire,buf[14]>>4)==(item["ts"],item["wire"],item["ip"])
        if item["ip"]==4:
            assert item["addr1"][-4:]==buf[26:30] and item["addr2"][-4:]==buf[30:34]
    rows.append(("mawi",64,"timestamp, wire length, IP version and IPv4 endpoint fields agree"))
with gzip.open(next(raw.rglob("updates.20250901.0000.gz")),"rb") as f:
    for item in sample("routing"):
        while True:
            sec,typ,sub,size=struct.unpack(">IHHI",f.read(12))
            body=f.read(size)
            if typ!=16 or sub not in (1,4,6,7,8,9,10,11):continue
            width=4 if sub in (4,7,9,11) else 2
            offset=width*2+4
            offset+=8 if body[offset-2:offset]==b"\x00\x01" else 32
            if body[offset+18]==2:break
        assert sec*10**6==item["ts"] and int.from_bytes(body[:width],"big")==item["peer"]
    rows.append(("routing",64,"BGP4MP time, peer and update type agree"))
with (cache/"checks/spotchecks.csv").open("w",newline="") as out:
    writer=csv.writer(out)
    writer.writerow(["source","observations","finding"])
    writer.writerows(rows)
print(rows)
