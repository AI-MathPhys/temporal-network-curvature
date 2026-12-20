"""Apply targeted results to a clean checkout. Run once on the pre-correction input tables."""
import sys,json,re
from pathlib import Path
import pandas as pd
import numpy as np
from clocks import MANGAL,SCALE

P=Path(__file__).resolve().parents[2]
V=P/'data'
U=V/'atlas_expansion'
Q=V/'atlas_consolidated'
S=P/'supplementary_data_1'
L=V/'atlas_coverage'
sys.path[:0]=[str(P/p) for p in ['src','experiments/atlas_expansion','experiments/theory_benchmarks','scripts/atlas_toolkit']]
import combine as co
from scipy.stats import spearmanr
ID='dataset_id'
F='canonical_family_id'
keys=[MANGAL]+SCALE
def read(name,base=V):
    return pd.read_csv(base/(name+'.csv'),low_memory=False,float_precision='round_trip')
def write(df,name,base=V):
    df.to_csv(base/(name+'.csv'),index=False,lineterminator='\n')
    if (base/(name+'.parquet')).exists():df.to_parquet(base/(name+'.parquet'),index=False,compression='zstd')
def update(df,mask,row):
    assert mask.sum()==1
    for k in df.columns.intersection(row):
        if pd.api.types.is_integer_dtype(df[k]) and isinstance(row[k],float) and (not np.isfinite(row[k]) or not row[k].is_integer()):
            df[k]=df[k].astype(float)
        val=row[k]
        if val=='' or val is None:val=np.nan
        if pd.api.types.is_bool_dtype(df[k]) and pd.isna(val):df[k]=df[k].astype(object)
        if pd.api.types.is_numeric_dtype(df[k]) and isinstance(val,str):df[k]=df[k].astype(object)
        df.loc[mask,k]=val

def splice(df,key,rows,fields):
    old=df.loc[df[ID]==key]
    assert len(old)
    fresh=[]
    for r in rows:
        part=old
        for f in fields:part=part[part[f]==r[f]]
        seed=part.iloc[0].to_dict() if len(part) else old.iloc[0].to_dict()
        fresh.append({**seed,**r})
    return pd.concat([df[df[ID]!=key],pd.DataFrame(fresh).reindex(columns=df.columns)],ignore_index=True)

def run(root):
    paths={json.loads((d/'features.json').read_bytes())[ID]:d for d in root.iterdir() if (d/'features.json').exists()}
    assert set(paths)==set(keys)
    def result(k,name):return json.loads((paths[k]/(name+'.json')).read_bytes())
    def rows(k,kind):
        return [json.loads(f.read_bytes()) for f in sorted(paths[k].glob(kind+'_*.json'))]
    def historical(n):return read('atlas381_'+n)
    def put(n,x):write(x,'atlas381_'+n)
    cat=read('complete_catalogue',S).set_index('record_id')
    assert cat.loc[MANGAL,'event_contribution']==145989
    spans={key:cat.loc[key,'duration']*1000 for key in SCALE}
    spans[MANGAL]=3665482200.
    resolution=dict(zip(keys,[60.,1.,1.,.001,60.]))
    e=historical('eligibility')
    gp=historical('group_propensity')
    sweeps=historical('group_propensity_sensitivity')
    rob=historical('observation_robustness')
    cl=read('val4_individual_clocks_fig1b')
    folding=read('folds',L)
    scores=read('scores',L)
    cross=historical('crossovers')
    curves=historical('horizon_ladder_curves')
    for k in keys:
        info=result(k,'features')
        info.update(verified_span=spans[k])
        if k==MANGAL:info.update(verified_events=131843,verified_nodes=8860)
        update(e,e[ID]==k,info)
        newq=result(k,'expanded')
        update(gp,gp[ID]==k,{**result(k,'base'),**{'expanded_'+c:z for c,z in newq.items()}})
        clock=result(k,'clock')
        if k in [MANGAL,SCALE[1]]:clock['clock_group']='Ecological_compilations'
        if k==MANGAL:update(cl,cl[ID]==k,{j:v for j,v in clock.items() if j!='entity_kappas'})
        if k==SCALE[1]:cl.loc[cl[ID]==k,'clock_group']=clock['clock_group']
        rob=splice(rob,k,result(k,'robustness'),['condition'])
        extra=next(p for p in paths[k].glob('*.json') if re.fullmatch('[a-f0-9]{20}',p.stem))
        for z in json.loads(extra.read_bytes()):
            update(folding,(folding[ID]==k)&(folding.panel==z['panel'])&(folding.fold==z['fold']),z)
        r=pd.read_csv(next((paths[k]/'scores').glob('*.csv'))).iloc[0].to_dict()
        update(scores,(scores[ID]==k)&(scores.panel=='rolling'),r)
        h=[r for r in rows(k,'ladder') if r['status']=='evaluated']
        if k!=MANGAL:
            ref=curves[curves[ID]==k].set_index('D_over_mu')
            assert len(ref)==len(h)
            for r in h:
                for col in ['delta_mc','delta_2hop','delta_dmp']:assert abs(ref.at[r['D_over_mu'],col]-r[col])<1e-10
        else:
            curves=splice(curves,k,h,['D_over_mu'])
            update(cross,cross[ID]==k,result(k,'trajectory'))
            sweeps=splice(sweeps,k,read('sweeps',paths[k]).to_dict('records'),['sweep_type'])
    for i,name in enumerate(['multiplicity','ordering_bootstrap']):
        frame=historical(name)
        frame=splice(frame,MANGAL,result(MANGAL,'multiplicity')[i],['D_over_mu'])
        put(name,frame)
    for n,frame in [('eligibility',e),('group_propensity',gp),('group_propensity_sensitivity',sweeps),
        ('observation_robustness',rob),('crossovers',cross),('horizon_ladder_curves',curves)]:put(n,frame)
    write(cl,'val4_individual_clocks_fig1b')
    write(folding,'folds',L)
    write(scores,'scores',L)
    def grid(v):
        for k in keys:
            for r in rows(k,'grid'):
                mask=(v[ID]==k)&(v.D_over_mu==r['D_over_mu'])&(v.p==r['p'])
                if not mask.any():continue
                if k!=MANGAL:
                    if r['status']=='evaluated':
                        assert abs(v.loc[mask,'delta_mc'].item()-r['delta_mc'])<1e-10
                    v.loc[mask,'block_mu']=r['block_mu']
                else:
                    if r['status']!='evaluated':
                        v=v.astype({c:'object' for c in v.columns if v[c].dtype=='bool' and c.startswith(('check','all_checks'))})
                        v.loc[mask,v.columns[v.columns.get_loc('block_mu')+1:].intersection(historical('spreading').columns)]=np.nan
                    update(v,mask,r)
        return v
    orig=grid(historical('spreading'))
    put('spreading',orig)
    bounds=historical('certified_bounds')
    for r in orig[orig[ID]==MANGAL].to_dict('records'):
        for nm in ['orig','shuf']:r['U_over_N2_'+nm]=r['U_'+nm]/r['N2_exact_'+nm]
        update(bounds,(bounds[ID]==MANGAL)&(bounds.D_over_mu==r['D_over_mu'])&(bounds.p==r['p']),r)
    put('certified_bounds',bounds)
    comp=grid(pd.read_parquet(U/'completed_spreading.parquet'))
    if 'delta_midpoint' in comp:comp=co.enrich(comp)
    co.save(comp,U,'completed_spreading')
    sp=co.enrich(grid(pd.read_parquet(U/'expanded_primary.parquet')))
    co.save(sp,U,'expanded_primary')
    add=pd.read_parquet(U/'new_eligibility.parquet').query('is_reference_view')
    big=pd.concat([e[~e[ID].isin(co.CORRECT)],add],ignore_index=True)
    co.geometry(big,U)
    co.refit(big,sp,root.parent,U)
    ref=pd.read_parquet(U/'refit_geometry.parquet')
    assert ref[ID].nunique()==387 and len(sp)==354
    revised_geometry=ref.set_index(ID)
    net=read('characterized_networks',S)
    fam=read('source_families',S)
    el=read('analysis_eligibility',S)
    for k in keys:
        item=e.loc[e[ID]==k].iloc[0].to_dict()
        item.update(descriptor_nodes=item['nodes'],descriptor_events=item['events'],descriptor_duration=item['duration'])
        item.update(result(k,'expanded'))
        if k==MANGAL:
            item.update({c:v for c,v in result(k,'clock').items() if c.startswith('kappa_')})
            update(fam,fam.family_id==k,{**{c:v for c,v in item.items() if c.startswith('kappa_')},'event_contribution':131843})
            update(el,el.network_id==k,dict(horizons_evaluated=6,evaluated_multiples='1, 2, 5, 10, 20, 50'))
        item['temporal_resolution']=resolution[k]
        cat.loc[k,'temporal_resolution']=resolution[k]
        update(net,net.network_id==k,item)
        cat.loc[k,'duration']=spans[k]
    cat.loc[MANGAL,['reviewed_events','reviewed_nodes','event_contribution','accounting_reason']]=[131843,8860,131843,'Dated subset only. Excludes 14,146 undated interactions.']
    for col,source in [('umap_x','refit_x'),('umap_y','refit_y'),('region_k9','leiden_k9'),('region_k8','leiden_k8')]:
        net[col]=net.network_id.where(net.network_id.isin(revised_geometry.index),net.record_id).map(revised_geometry[source])
        assert net[col].notna().all()
    write(net,'characterized_networks',S)
    write(fam,'source_families',S)
    write(el,'analysis_eligibility',S)
    write(cat.reset_index(),'complete_catalogue',S)
    for base in (S,U):
        inv=read('inventory',base)
        inv['nonredundant']-=14146
        write(inv,'inventory',base)
    print('Core tables complete')
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
