"""Check the stored acquisition inventory independently of format decoding."""
import csv,hashlib,sys
from pathlib import Path
inventory,store,out=map(Path,sys.argv[1:])
selected=("google:clusterdata-","alibaba:microservices-","nasdaq:totalview-","mawi:traffic-","routing:ripe-ris",
          "rescan:figshare-solana","quantum:urban-","quantum:metropolitan-","quantum:entanglement-distillation","quantum:multinode-")
csv.field_size_limit(64<<20)
rows=[]
with inventory.open(encoding="utf-8-sig") as f:
    for r in csv.DictReader(f):
        if not r["dataset_id"].startswith(selected):
            continue
        for name,expected in zip(r["raw_paths"].split("|"),r["raw_sha256"].split("|"),strict=True):
            p=store/name
            with p.open("rb") as h:
                digest=hashlib.file_digest(h,"sha256").hexdigest()
            if digest!=expected:
                raise ValueError(name)
            rows.append((r["dataset_id"],p.name,p.stat().st_size,digest))
        print(r["dataset_id"],len(rows),flush=True)
assert len(set(r[0] for r in rows))==10
with out.open("w",newline="",encoding="utf8") as f:
    writer=csv.writer(f)
    writer.writerow(["record_id","asset","bytes","sha256"])
    writer.writerows(rows)
