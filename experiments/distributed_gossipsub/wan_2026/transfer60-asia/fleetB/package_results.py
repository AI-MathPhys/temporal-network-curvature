import csv,json,statistics,hashlib,zipfile
from pathlib import Path
w=Path(__file__).resolve().parent.parent
out=w/"verified"
def read(p):
    return json.loads(p.read_text())
def save(p,x):
    (out/p).write_text(json.dumps(x,indent=2,allow_nan=False)+"\n")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def table(p,rows):
    with (out/p).open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
def evidence():
    costs=[]
    for folder in ("ops","run","live","continuation","fleetB","fleetC"):
        rec=read(w/folder/"teardown.json")
        assert rec['verified_empty']
        tx=rec["total_tx_GiB"]
        if folder in ("fleetB","fleetC"):
            p=list((w/folder/"measurements").glob("*/resources.json"))
            tx=max(sum(int(x['after'][nic].split()[9]) for x in read(f) for nic in ('eth0:', 'eth1:'))/2**30 for f in p)
        costs.append(dict(folder=folder,elapsed_hours=rec["hours"],last_measured_tx_GiB=tx,verified_empty=rec["verified_empty"],epoch=rec['epoch']))
    save("cleanup.json",dict(attempts=costs,prior_reserve_usd=4.30,conservative_estimate_before_tax_usd=4.30+costs[-1]["elapsed_hours"]+0.01*costs[-1]["last_measured_tx_GiB"],revocation_verified=(w/"fleetC"/"revoked").is_file()))
    print(read(out/"cleanup.json"))
    lock=w/"live"/"measurements"/"predictions.json"
    save("schedules.json",dict(frozen_sha256=sha(lock),phases_ms=read(lock)["fit"]["phases"]))
    index=[]
    for label,folder in [("A","live"),("B","fleetB"),("C","fleetC")]:
        for p in sorted((w/folder/"measurements").glob("*/manifest.json")):
            d=p.parent
            checks=d/"checksums.json"
            status="verified" if checks.exists() else "interrupted"
            files=read(checks) if checks.exists() else {x.name:sha(x) for x in d.iterdir() if x.is_file()}
            for k,v in files.items():
                assert len(v)==64 and "/" not in k and "\\" not in k
                index.append(dict(fleet=label,trial=d.name,status=status,file=k,sha256=v))
    table("hashes.csv",index)
    print(len(index))
if __name__=="__main__":evidence()
