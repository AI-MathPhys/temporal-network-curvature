"""Re-evaluate the targeted Atlas streams with the archived schedules and gates.
Run with PYTHONHASHSEED=20261212 and a private, empty output directory.
"""
import sys, json, os
from pathlib import Path
import pandas as pd
import numpy as np
from clocks import MANGAL,SCALE

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/p) for p in ['src','experiments/theory_benchmarks','experiments/atlas_coverage','scripts/atlas_toolkit']]
import exp_atlas381_stage1_eligibility as eligibility
import exp_atlas_reconcile_stage2a_characterization as char
import exp_atlas381_stage2_spreading as sim
import exp_atlas381_stage3_multiplicity as multiplicity
import exp_atlas381_stage4_propensity as gp
import exp_atlas381_stage5_crossovers as hor
import exp_atlas381_stage7_robustness_and_summary as rob
import exp_val3_4_blocks_and_clocks as clocks
from temporal_curvature.shards import timestamp_shuffle,compute_mu
import support,score

def save(path,obj):
    def convert(a):
        return a.tolist() if hasattr(a,'tolist') else str(a)
    path.write_text(json.dumps(obj,default=convert),encoding='utf8')

def evaluate(key,path,out):
    out.mkdir(exist_ok=True,parents=True)
    def row(name):
        return pd.read_csv(ROOT/'data'/f'{name}.csv',low_memory=False).set_index('dataset_id',drop=False).loc[key].to_dict()
    q=row('atlas381_eligibility')
    q.update(path=str(path),local_npz_relpath=path.name,atlas_dir=str(path.parent),
        primary_events=q['primary_events_full'],primary_nodes=q['primary_nodes_full'],eval_dynamics=True,
        eval_propensity=key in [MANGAL,SCALE[0]],eval_crossover=key==MANGAL)
    if key==MANGAL:q.update(primary_events=131843,primary_nodes=8860)
    if not (out/'features.json').exists():
        r={**char._char_worker(q),**eligibility._audit_one_shard(q)}
        r.update(eligibility._classify_eligibility(pd.Series({**q,**r})))
        save(out/'features.json',r)
    print(key,'features',flush=True)
    q['clock_group']=row('atlas_consolidated/family_clocks')['clock_group']
    if not (out/'clock.json').exists():save(out/'clock.json',clocks._clock_worker(q))
    if not (out/'multiplicity.json').exists():save(out/'multiplicity.json',multiplicity._worker_network_multiplicity(q))
    r=row('atlas381_group_propensity')
    for name,budget,cap in [('base',150000,2000),('expanded',int(r['expanded_event_budget']),5000)]:
        if (out/(name+'.json')).exists():continue
        groups=gp._load_block_groups(path,key,r['event_class'],budget,'densest')
        stat=gp._annotate_dual_qual(gp.score_dataset_group_propensity(groups,max_candidates=cap,seed=gp.SEED))
        save(out/(name+'.json'),stat)
        print(key,name,stat['degk_classification'],flush=True)
    (out/'scores').mkdir(exist_ok=True)
    if not list((out/'scores').glob('*.csv')):
        x=support.events(path)
        save(support.output_for(out,key),support.scan(x))
        del x
        score.process((key,path,q['primary_events'],True),out)
    if not (out/'robustness.json').exists():save(out/'robustness.json',rob._worker_observation_robustness(q))
    x=sim.load_fast_contiguous_csr(path,max_events=150000)
    t,ptr,flat,n=[x[k] for k in ['time','ptr','flat','n']]
    mu=compute_mu(t,ptr,flat)
    shuffles=[timestamp_shuffle(t,ptr,flat,seed=sim.SEED+7+101*r) for r in range(3)]
    tasks=[('grid',dd,p,prim) for dd,p,prim in sim.GRID_CONDITIONS]+[('ladder',dd,hor.P_PRIMARY,False) for dd in hor.HORIZON_LADDER]
    series=[]
    for name,dd,p,prim in tasks:
        dest=out/f'{name}_{int(dd)}_{int(p*100)}.json'
        if not dest.exists():
            init,mx,tar=(15,45,.02) if name=='ladder' else ((20,60,.015) if prim else (12,32,.025))
            if (t[-1]-t[0])/mu<1.02*dd:r=dict(status='statistically_ineligible',reason='insufficient_span')
            else:
                r=sim._eval_single_condition(t,ptr,flat,n,mu,shuffles if prim or name=='ladder' else shuffles[:2],
                    d_mult=float(dd),p=p,n_win=20,n_src=6,mc_init=init,mc_max=mx,rel_se_target=tar,
                    seed=sim.SEED,run_legacy_tie_check=prim and key!=SCALE[2],wall_deadline=None,track_memory=False)
            r.update(dataset_id=key,D_over_mu=dd,p=p,block_nodes=n,block_events=len(t),block_mu=mu)
            save(dest,r)
        r=json.loads(dest.read_bytes())
        if name=='ladder' and r['status']=='evaluated':series.append(r)
        print(key,name,dd,p,r.get('delta_mc'),flush=True)
    save(out/'trajectory.json',hor.summarize_ladder({},150000,series)[0])

if __name__=='__main__':
    if os.environ.get('PYTHONHASHSEED')!='20261212':raise SystemExit('Set PYTHONHASHSEED=20261212 before starting Python.')
    evaluate(sys.argv[1],Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
