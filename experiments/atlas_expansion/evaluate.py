"""Characterize new observations using frozen Atlas routines without overwriting their outputs."""
import argparse
import json
import sys
import time
from pathlib import Path
import pandas as pd
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"theory_benchmarks"))
import exp_atlas381_stage1_eligibility as audit
import exp_atlas381_stage2_spreading as spread
import exp_atlas381_stage3_multiplicity as rank
import exp_atlas381_stage4_propensity as propensity
import exp_atlas381_stage5_crossovers as ladder
import exp_atlas381_stage7_robustness_and_summary as robustness
import exp_atlas_reconcile_stage2a_characterization as features
from exp_atlas_recovery import execute

DOMAINS={"google":"Computing & cyber","alibaba":"Computing & cyber",
         "mawi":"Computing & cyber","mawi_flow":"Computing & cyber",
         "ripe":"Computing & cyber","nasdaq":"Commerce & markets",
         "mooc":"Human social","school2011":"Human social","school2012":"Human social"}


def run(out,name,fn):
    p=out/(name+".json")
    if p.exists():
        return json.loads(p.read_bytes())
    start=time.perf_counter()
    data=fn()
    def fix(x):
        if isinstance(x,np.ndarray):
            return x.tolist()
        if isinstance(x,np.generic):
            return x.item()
        raise TypeError(type(x))
    tmp=p.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,default=fix),encoding="utf8")
    tmp.replace(p)
    print(out.name,name,round(time.perf_counter()-start,1),flush=True)
    return json.loads(p.read_bytes())


def process(root,name,steps):
    path=root/"arrays"/(name+".npz")
    out=root/"analysis"/name
    out.mkdir(exist_ok=True,parents=True)
    meta=json.loads(path.with_suffix(".json").read_bytes())
    did=meta["dataset_id"]
    family=meta.get("analysis_family",did.removesuffix(":flow"))
    task=dict(dataset_id=did,canonical_family_id=family,mirror_dedup_family_id=family,
              canonical_domain=DOMAINS[name],family_representation_stratum="dyadic_only",
              is_cohort_canonical_rep=name not in ("mawi_flow","school2012"),region_k9=-1,region_k8=-1,
              legacy_vs_new_stratum="correction" if name.startswith(("school","mooc")) else "expansion",
              primary_events=meta["events"],primary_nodes=meta["node_count_including_dense_id_range"],
              primary_events_full=meta["events"],local_npz_relpath=path.name,atlas_dir=str(path.parent),
              event_class="native_event",path=str(path))
    info=run(out,"eligibility",lambda:audit._audit_one_shard(task))
    if not info["block_loaded"]:
        raise RuntimeError(info["block_load_error"])
    task.update(info)
    task.update(run(out,"qualifications",lambda:audit._classify_eligibility(pd.Series(task))))
    print(name,task["block_nodes"],task["block_events"],task["elig_spreading_d10"],task["block_span_over_mu"],flush=True)
    if "base" in steps:
        run(out,"features",lambda:features._char_worker(task))
    if "spread" in steps:
        for d,p,primary in spread.GRID_CONDITIONS:
            if not primary and task["elig_spreading_d10"]!="eligible":
                break
            params=dict(task,condition=(d,p),primary_seconds=7200,secondary_seconds=3600,
                        pair_limit=10**9,fast=False)
            print(execute((params,out/f"D{int(d)}_p{round(p*100)}.json")),flush=True)
    if "tails" in steps:
        run(out,"tails",lambda:rank._worker_network_multiplicity(dict(task,export_grid=True,spectrum_dir=out)))
    if "rank" in steps:
        run(out,"multiplicity",lambda:rank._worker_network_multiplicity(dict(task,export_grid=True)))
    if "grid" in steps:
        run(out,"full_grid",lambda:rank._worker_network_multiplicity(dict(task,export_grid=True)))
    if "propensity" in steps:
        run(out,"propensity",lambda:propensity._worker_propensity(task))
    if "ladder" in steps:
        run(out,"ladder",lambda:ladder._worker_network_ladder(task))
    if "robustness" in steps:
        gp=json.loads((out/"propensity.json").read_bytes())[0]
        cr=json.loads((out/"ladder.json").read_bytes())[0]
        task.update(eval_propensity=bool(gp.get("qual_primary_0p5_50_20")) and info["shard_size_bytes"]<=200000000,
                    eval_crossover=bool(cr["has_all_8_horizons"] and cr.get("obs_has_forward")==1),
                    eval_dynamics=task["elig_spreading_d10"]=="eligible")
        run(out,"robustness",lambda:robustness._worker_observation_robustness(task))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("root",type=Path)
    ap.add_argument("names",nargs="+",choices=DOMAINS)
    ap.add_argument("--steps",default="base,spread,rank,propensity,ladder,robustness")
    opt=ap.parse_args()
    for name in opt.names:
        process(opt.root.resolve(),name,opt.steps.split(","))
