"""Additional legacy protocols use a distinct at-most-400k event block."""
import sys,json,os,zipfile
from pathlib import Path
import numpy as np
from combine import names,DOMAINS,FROZEN,load
import exp_val3_4_blocks_and_clocks as clocks
import exp_alt_reference_models as alt
import exp_multiplicity_spectrum_and_phase as phase
from evaluate import run

def prefix(src,dst):
    if dst.exists():return
    data={}
    with zipfile.ZipFile(src) as z:
        for key in ("src","dst","time"):
            with z.open(key+".npy") as f:
                version=np.lib.format.read_magic(f)
                shape,_,dtype={(1,0):np.lib.format.read_array_header_1_0,
                               (2,0):np.lib.format.read_array_header_2_0}[version](f)
                data[key]=np.frombuffer(f.read(400001*dtype.itemsize),dtype=dtype)
    with np.load(src,allow_pickle=False) as a:
        data["metadata_json"]=a["metadata_json"]
    assert np.all(np.diff(data["time"])>=0)
    np.savez(dst,**data)


def main(base,mode,selected):
    proto=load(FROZEN.parent/"configs/exp_three_programmes_protocol.json")["experiment_1_alternative_reference_models"]
    for name in selected:
        path=base/"arrays"/(name+".npz")
        out=base/"analysis"/name
        meta=load(path.with_suffix(".json"))
        did=meta["dataset_id"]
        fam=meta.get("analysis_family",did.removesuffix(":flow"))
        dom=DOMAINS[name]
        if mode=="clock":
            assert os.environ.get("PYTHONHASHSEED")=="0"
            task=dict(dataset_id=did,canonical_family_id=fam,canonical_domain=dom,clock_group=clocks._assign_clock_group(fam,did,dom,did),path=path)
            run(out,"clocks",lambda:clocks._clock_worker(task))
            continue
        small=out/"block.npz"
        prefix(path,small)
        if mode=="phase":
            d=load(out/"eligibility.json")
            ratio=d["n_unique_pairs"]/d["block_events"]
            run(out,"phase",lambda:phase.process_one_shard((did,small,dom,ratio)))
        if mode=="alt":
            task=dict(dataset_id=did,shard_path=small,family=fam,curated_domain=dom,n_realizations=proto["n_realizations"],
                horizons=proto["horizons_d_over_mu"],p_list=proto["transmission_probs"],
                bin_ladder=proto["redistribution_bin_ladder_over_mu"],min_swappable_frac=proto["redistribution_min_swappable_frac"],
                seed=proto["rng_seed"]+1009*names.index(name))
            run(out,"alternative",lambda:alt.process_one_network(task))


if __name__=="__main__":
    main(Path(sys.argv[1]),sys.argv[2],sys.argv[3:] or names)
