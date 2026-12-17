"""Package the validated local set without heavy traces or development files."""
import ast
import csv
import hashlib
import json
import zipfile
from build import ROOT, digest, build
from replay import require


def main():
    rows=build()
    summary=json.loads((ROOT/"summary.json").read_text())
    require(summary["plan_sha256"]==digest(ROOT/"plan.json") and summary["verified_runs"]==40,"Validation stale")
    with (ROOT/"validation.csv").open(newline="") as f:
        records=list(csv.DictReader(f))
    require(len(records)==40,"Missing records")
    files=[ROOT/f for f in ("plan.json","queue.csv","paired.csv","validation.csv","summary.json","README.md",
             "requirements-validation.txt","controller.py","build.py","validate.py","replay.py","audit.py",
             "test_capacity.py","package.py")]
    for r,rec in zip(rows,records):
        name=r["name"]
        d=ROOT/"work"/name
        require(rec["name"]==name and rec["script_sha256"]==r["sha256"] and rec["log_sha256"]==digest(d/"stdout.log")
                and rec["trace_sha256"]==digest(d/(name+".npz")),"Stale records")
        files.extend([ROOT/r["file"],d/"stdout.log",d/"observed.json",d/(name+".json")])
    archive=ROOT/"TNC-B1-40.zip"
    with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p,p.relative_to(ROOT).as_posix())
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==len(files),"Archive error")
        for r in rows:
            data=z.read(r["file"])
            ast.parse(data,feature_version=(3,10))
            require(hashlib.sha256(data).hexdigest()==r["sha256"],"Archived script changed")
    print(archive.name,archive.stat().st_size,digest(archive),"40 scripts verified")


if __name__=="__main__":
    main()
