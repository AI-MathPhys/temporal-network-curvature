"""Stage separately corrected inputs, verifying digests from the importer audit."""
import csv,hashlib,shutil,json,sys
from pathlib import Path
base,dest=map(Path,sys.argv[1:3])
overlay = Path(sys.argv[3]) if len(sys.argv) > 3 else base / "overlay.csv"
for r in csv.DictReader(overlay.open(encoding="utf-8-sig")):
    sid=r["stream_id"]
    if sid=="snap:act-mooc":
        name="mooc"
    elif "high-school-dynamic-contact-networks:" in sid:
        name="school"+sid.split(":")[-1]
    else:
        continue
    path=base/r["path"]
    assert hashlib.sha256(path.read_bytes()).hexdigest()==r["npz_sha256"]
    target=dest/"arrays"/(name+".npz")
    shutil.copyfile(path,target)
    target.with_suffix(".json").write_text(json.dumps(dict(dataset_id=sid,analysis_family=r["dataset_id"],
        events=int(r["events"]),node_count_including_dense_id_range=int(r["nodes"]))))
