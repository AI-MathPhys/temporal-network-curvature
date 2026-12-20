"""Compare full event identities and every eligible individual's normalized gaps for one scale-only revision."""
import json, sys, zipfile
from pathlib import Path
import numpy as np
from clocks import SCALE
from evaluate_revision import clocks

def audit(dataset, historical, corrected):
    if not __debug__ or dataset not in SCALE:
        raise ValueError("Use a scale-only record with assertions enabled")
    with zipfile.ZipFile(historical) as a, zipfile.ZipFile(corrected) as b:
        assert set(a.namelist())==set(b.namelist())
        for name in a.namelist():
            if name in ("metadata_json.npy","time.npy","end.npy"):
                continue
            with a.open(name) as x,b.open(name) as y:
                while chunk:=x.read(4194304):
                    assert chunk==y.read(len(chunk)),name
                assert not y.read(1)
    with np.load(historical,allow_pickle=False) as a, np.load(corrected,allow_pickle=False) as b:
        assert json.loads(str(b["metadata_json"]))["atlas_clock_revision"]=="1.3.0"
        for name in ["time","end"]:
            if name not in a:
                continue
            x,y=a[name],b[name]
            assert len(x)==len(y)
            for j in range(0,len(x),1000000):
                s=slice(max(0,j-1),j+1000000)
                assert np.array_equal(x[s]*1000,y[s],equal_nan=True)
                if name=="time":
                    assert np.array_equal(np.sign(np.diff(x[s])),np.sign(np.diff(y[s])))
            if name=="time":
                events=len(x)
            del x,y
    old,new=[clocks.load_fast_contiguous_csr(Path(p),max_events=150000) for p in (historical,corrected)]
    for k in ["ptr","flat"]:
        assert np.array_equal(old[k],new[k])
    assert np.array_equal(old["time"]*1000,new["time"])
    # Use every eligible node, independent of the historical draw of up to 500.
    idx=np.repeat(np.arange(len(old["time"])),np.diff(old["ptr"]))
    order=np.argsort(old["flat"],kind="stable")
    cuts=np.flatnonzero(np.diff(old["flat"][order]))+1
    err=[]
    for group in np.split(idx[order],cuts):
        if len(group)<=clocks.MIN_ENTITY_GAPS:
            continue
        x,y=[np.diff(np.unique(q["time"][group])) for q in (old,new)]
        assert len(x)==len(y)
        if len(x)<clocks.MIN_ENTITY_GAPS:
            continue
        err.append(np.max(np.abs(x/x.mean()-y/y.mean())))
    return dict(record_id=dataset,events=events,identical_event_members=True,order_and_ties_preserved=True,
                block_events=len(old["time"]),eligible_individuals=len(err),max_abs_normalized_gap_difference=float(max(err)))

if __name__=="__main__":
    print(json.dumps(audit(*sys.argv[1:])))
