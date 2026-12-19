"""External check using the standard Atlas protocol on observed airport pairs.

Run from the paper code checkout with the Atlas expansion dependencies. The first
reception clock and exclusion from the core are fixed before the standard run.
Use the selected day only for sensitivity, as specified in PROTOCOL.md.
"""
from pathlib import Path
import sys, json
import pandas as pd
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"atlas_expansion"))
from flights import load_day
from evaluate import process, DOMAINS
from combine import save, load, enrich, external, frozen, primary
from secondary import main as secondary

def main(input_file,base,out):
    out.mkdir(parents=True,exist_ok=True)
    arrays=base/"arrays"
    arrays.mkdir(parents=True,exist_ok=True)
    first,last,a,b,labels,audit=load_day(input_file)
    assert len(first)==54155 and len(labels)==6403
    idx=first.argsort(kind="stable")
    t=first[idx]
    meta=dict(dataset_id="opensky:historical-air-traffic",event_encoding="dyadic",event_class="native_event",
         time_unit="seconds",node_count_including_dense_id_range=len(labels),directed=True,bipartite=False,
         eventization="First reception of a unique flight leg. Atlas SI acts on unordered participant pairs.",
         time_origin=int(t[0]),ticks_per_second=1,events=len(t),span_ticks=int(t[-1]-t[0]),
         distinct_timestamps=len(np.unique(t)),max_gap_ticks=int(np.diff(t).max()))
    np.savez(arrays/"airport.npz",time=(t-t[0]).astype(float),src=a[idx],dst=b[idx],weight=np.ones(len(t)),
        layer=np.zeros(len(t),dtype=int),phase=np.zeros(len(t),dtype=int),end=np.full(len(t),np.nan),
        node_external_id=np.array([],dtype="U1"),event_ptr=np.array([],dtype="i8"),event_nodes=np.array([],dtype="i8"),
        event_roles=np.array([],dtype="i1"),layer_labels=np.array(["native"]),phase_labels=np.array(["observed"]),
        metadata_json=np.array(json.dumps(meta)))
    (arrays/"airport.json").write_text(json.dumps(meta))
    DOMAINS["airport"]="Infrastructure & mobility"
    process(base,"airport","base spread rank tails propensity ladder robustness".split())
    secondary(base,"clock",["airport"])
    path=base/"analysis/airport"
    rows=[]
    for file in sorted(path.glob("D*.json")):
        row=load(file)
        row.pop("profile",None)
        rows.append(row)
    d=enrich(pd.DataFrame(rows)).assign(panel="airport_external",stream="airport",is_reference_view=False)
    assert len(d)==5 and len(primary(d))==1 and d.loc[d.status=="evaluated","all_checks_pass"].all()
    save(d,out,"airport_spreading")
    info={**load(path/"features.json"),**load(path/"eligibility.json"),**load(path/"qualifications.json")}
    el=pd.DataFrame([{k:v for k,v in info.items() if not any(s in k.lower() for s in ("local_","path","filename"))}])
    save(el,out,"airport_eligibility")
    train=frozen("spreading")
    external(frozen("eligibility"),train,train,{"spreading":d,"eligibility":el},out)
    for key,col in (("tails",["multiplicity","ordering"]),("propensity",["propensity","sensitivity"]),
                    ("ladder",["crossovers","curves"])):
        for name,data in zip(col,load(path/(key+".json")),strict=True):
            save(pd.DataFrame(data if isinstance(data,list) else [data]),out,"airport_"+name)
    clock=load(path/"clocks.json")
    clock.pop("entity_kappas",None)
    save(pd.DataFrame([clock]),out,"airport_clocks")
    save(pd.DataFrame(load(path/"robustness.json")),out,"airport_robustness")
    save(pd.DataFrame([audit]),out,"airport_selection")
    print(d[["D_over_mu","p","status","delta_mc","delta_mc_se","delta_2hop","delta_midpoint","delta_dmp","certified_sign"]].to_string(index=False))

if __name__=="__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
