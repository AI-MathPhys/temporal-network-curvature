"""Rerun the two separate 165-stream studies for dated Mangal without changing the cohort or seed index."""
import json,sys
from pathlib import Path
import pandas as pd
import numpy as np
from clocks import MANGAL
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/p) for p in ['src','experiments/theory_benchmarks','experiments/atlas_coverage','scripts/atlas_toolkit']]
import exp_alt_reference_models as alt
import exp_multiplicity_spectrum_and_phase as ph
import exp_atlas381_stage4_propensity as gp
def run(path,out):
    p=json.loads((ROOT/'configs/exp_three_programmes_protocol.json').read_bytes())['experiment_1_alternative_reference_models']
    c=pd.read_csv(ROOT/'data/atlas_contagion_165_short.csv')
    c['_is_grp']=(c.encoding=='group').astype(int)
    c=c.sort_values(['_is_grp','events'],ascending=[False,False]).reset_index(drop=True)
    row=c[c.dataset_id==MANGAL].iloc[0]
    cfg=dict(dataset_id=MANGAL,shard_path=str(path),family=row.family,curated_domain=row.curated_domain,n_realizations=10,
        horizons=p['horizons_d_over_mu'],p_list=p['transmission_probs'],bin_ladder=p['redistribution_bin_ladder_over_mu'],
        min_swappable_frac=p['redistribution_min_swappable_frac'],seed=int(p['rng_seed'])+1009*row.name)
    result=alt.process_one_network(cfg)
    pd.DataFrame(result).to_csv(out/'alt.csv',index=False)
    st=ph.load_shard(path)
    ratio=len(np.unique(st['flat'].reshape(-1,2),axis=0))/len(st['time'])
    rows,summ=ph.process_one_shard((MANGAL,path,row.curated_domain,ratio))
    pd.DataFrame(rows).to_csv(out/'phase.csv',index=False)
    pd.DataFrame([summ]).to_csv(out/'partners.csv',index=False)
    q=pd.read_csv(ROOT/'data/atlas381_eligibility.csv',low_memory=False).loc[lambda x:x.dataset_id==MANGAL].iloc[0].to_dict()
    q.update(atlas_dir=str(path.parent),local_npz_relpath=path.name,primary_events_full=131843,file_size_bytes=path.stat().st_size)
    _,sweeps=gp._worker_propensity(q)
    pd.DataFrame(sweeps).to_csv(out/'sweeps.csv',index=False)
if __name__=='__main__':run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
