"""Convert historical NPZ times exactly once. Never overwrite the provider input."""
from pathlib import Path
import argparse, json, shutil, zipfile
import numpy as np

MANGAL = "rescan:mangal-repository"
SCALE = ["nyctlc:trip-records", "rescan:globi-repository", "citibike:trip-histories", "rescan:zenodo-bluesky-v3"]

def correct(source, target, dataset, original_dates=None):
    target = Path(target)
    with np.load(source,allow_pickle=False) as z:
        meta=json.loads(str(z["metadata_json"]))
        assert meta["dataset_id"] == dataset and "atlas_clock_revision" not in meta
        meta.update(atlas_clock_revision="1.3.0",time_unit="seconds")
        if dataset==MANGAL:
            import pandas as pd
            q=pd.read_parquet(original_dates)
            t=pd.to_datetime(q["http://rs.tdwg.org/dwc/terms/eventDate"],errors="coerce",utc=True)
            assert t.isna().sum()==14146 and len(q)==145989
            order=np.argsort(t.astype("int64").to_numpy(),kind="stable")
            raw=q.iloc[order]
            arrays={k:z[k] for k in z.files}
            for key,field in [("src","sourceTaxonName"),("dst","targetTaxonName")]:
                assert np.array_equal(arrays["node_external_id"][arrays[key]],raw[field].astype(str).values)
            keep=t.iloc[order].notna().to_numpy()
            for k in arrays:
                if arrays[k].shape==(len(q),):arrays[k]=arrays[k][keep]
            elapsed=(t.iloc[order[keep]]-t.min()).dt.total_seconds().to_numpy()
            arrays["time"]=elapsed
            used=np.unique(np.r_[arrays["src"],arrays["dst"]])
            for key in ("src","dst"):arrays[key]=np.searchsorted(used,arrays[key])
            arrays["node_external_id"]=arrays["node_external_id"][used]
            assert (len(used),len(elapsed),len(np.unique(elapsed)))==(8860,131843,1404)
            meta.update(time_origin=t.min().timestamp(),full_event_count=len(elapsed),node_count_including_dense_id_range=len(used),
                        full_duration=float(elapsed[-1]),undated_excluded=14146)
            arrays["metadata_json"]=np.array(json.dumps(meta))
            with target.open("xb") as stream:np.savez_compressed(stream,**arrays)
            return
    if dataset not in SCALE:raise ValueError(dataset)
    for k in ("full_duration","time_origin","duration","time_origin_unix"):
        if isinstance(meta.get(k),(float,int)):meta[k]*=1000
    meta.update(seconds_per_historical_unit=1000)
    codec=zipfile.ZIP_STORED if dataset in SCALE[2:] else zipfile.ZIP_DEFLATED
    with zipfile.ZipFile(source) as z,zipfile.ZipFile(target,"x",compression=codec,allowZip64=True) as out:
        for name in z.namelist():
            with z.open(name) as f,out.open(name,"w",force_zip64=True) as dest:
                if name=="metadata_json.npy":
                    np.lib.format.write_array(dest,np.array(json.dumps(meta)),allow_pickle=False)
                elif name in ("time.npy","end.npy"):
                    assert np.lib.format.read_magic(f)==(1,0)
                    shape,fortran,dt=np.lib.format.read_array_header_1_0(f)
                    assert dt==np.dtype("float64") or not shape[0]
                    np.lib.format.write_array_header_1_0(dest,dict(descr=dt.str,fortran_order=fortran,shape=shape))
                    prev=None
                    while chunk:=f.read(8*1024*1024):
                        x=np.frombuffer(chunk,dtype=dt)
                        if name=="time.npy":
                            xx=x if prev is None else np.r_[prev,x]
                            assert np.isfinite(xx).all()
                            assert np.array_equal(np.sign(np.diff(xx)),np.sign(np.diff(xx*1000.)))
                            prev=x[-1]
                        dest.write((x*1000.).tobytes())
                else:shutil.copyfileobj(f,dest,4194304)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("dataset",choices=[MANGAL]+SCALE)
    p.add_argument("source",type=Path)
    p.add_argument("target",type=Path)
    p.add_argument("--mangal-interactions",type=Path)
    a=p.parse_args()
    correct(a.source,a.target,a.dataset,a.mangal_interactions)
