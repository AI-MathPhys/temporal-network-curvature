"""Produce disclosure tables from public atlas summaries and audit fold files."""
from support import *
from sklearn.preprocessing import SplineTransformer
from sklearn.linear_model import LinearRegression
from scipy.stats import rankdata
import sys

work,out=map(Path,sys.argv[1:])
out.mkdir(exist_ok=True,parents=True)
def save(name,x):
    x.to_csv(out/(name+'.csv'),index=False,lineterminator='\n')
def read(path):return pd.read_csv(path,low_memory=False)
def joined(name):
    old=read(D/f'atlas381_{name}.csv')
    new=read(A/f'new_{name}.csv').query('is_reference_view')
    return pd.concat([old[~old[ID].isin(['snap:act-mooc','sociopatterns:high-school-dynamic-contact-networks'])],new],ignore_index=True)
def corr(a,b,w):
    c=np.cov(a,b,aweights=w)
    return c[0,1]/np.sqrt(c[0,0]*c[1,1])
def boot(x):
    return np.quantile(np.random.default_rng(20261219).choice(x,(4000,len(x))).mean(axis=1),[.025,.975])
def weights(x):return 1/x[F].map(x[F].value_counts())
d=cohort()
a=read(S/'analysis_eligibility.csv')
fam=a.query("unit=='Family'").set_index(F)
fam=fam.join(read(S/'source_families.csv').set_index(F)[['clock_record','kappa_node_mle_median','marginal_fit']])
for col in ['marginal_waiting','individual_clock','coarsening']:
    fam[col]=fam[col].eq(True)
a=a.query("unit=='Network'").set_index('network_id')
old=read(D/'atlas381_group_propensity.csv').set_index(ID)
g=old.filter(regex='^expanded_').rename(columns=lambda k:k.removeprefix('expanded_'))
new=read(A/'propensity_selected.csv').query("is_reference_view").set_index(ID)
g=pd.concat([g.drop(index=g.index.intersection(new.index)),new[g.columns]]).loc[d.index]
b=d.primary_propensity
assert (b==g['qual_primary_0p5_50_20']).all() and (d.strict_propensity==g['qual_strict_2p0_100_50']).all()
assert len(d)==387 and b.sum()==177
x=d[['network_id','record_id','title',F,'domain','native_representation','verified_nodes','verified_events','verified_span','block_distinct_timestamps','I5_tie_recurrence','F2_iet_burstiness','I4_hub_dominance','primary_propensity','strict_propensity','multiplicity','spreading','four_horizons','eight_horizons','robustness']].copy()
x=x.join(g.add_prefix('original_')).join(a[['rank_reason','spreading_reason','horizon_reason','robustness_reason']],on='network_id')
x=x.join(fam[['marginal_waiting','individual_clock','coarsening']].add_prefix('family_'),on=F)
def reason(row):
    if row.status!='scored':return row.status
    return '+'.join(k for k,ok in [('coverage',row.candidate_coverage>=.005),('events',row.events_scored>=50),('timestamps',row.timestamps_scored>=20)] if not ok) or 'qualified'
x['reason']=g.apply(reason,axis=1)
assert x.reason.eq('qualified').equals(b)
sw=joined('group_propensity_sensitivity')
assert not sw.duplicated([ID,'sweep_type']).any() and set(sw[ID])==set(d.index)
sweep=sw.pivot(index=ID,columns='sweep_type',values='qual_primary_0p5_50_20')
x['any_prior_sweep']=sweep.eq(True).any(axis=1)
x['prior_passing_sweeps']=sweep.eq(True).apply(lambda r:'|'.join(r.index[r]),axis=1)
save('historical_sweeps',sw[[ID,'sweep_type','status','event_budget','max_candidates','block_mode','candidate_coverage','events_scored','timestamps_scored','qual_primary_0p5_50_20']].sort_values([ID,'sweep_type']))
folds=read(work/'folds.csv').sort_values([ID,'panel','fold'])
assert len(folds)==387*7 and not folds.duplicated([ID,'panel','fold']).any()
assert folds.groupby(ID).source_n.first().eq(d.verified_events).all()
assert folds.groupby(ID).source_n.nunique().max()==1
save('folds',folds)
x=x.join(read(work/'prefix.csv').set_index(ID))
assert x.prefix_check.notna().all() and not x.prefix_check.eq('check_tail').any()
x=x.join(folds.groupby(ID)[['n','distinct']].first().add_prefix('prefix_'))
for panel,block in folds.groupby('panel'):
    m=block.groupby(ID)[['test','eligible','timestamps']].sum()
    m['coverage']=m.eligible/m.test.replace(0,np.nan)
    m['pass']=(m.eligible>=50)&(m.timestamps>=20)&(m.coverage>=.005)
    m['strict']=(m.eligible>=100)&(m.timestamps>=50)&(m.coverage>=.02)
    m['periods']=block.timestamps.ge(10).groupby(block.dataset_id).sum()
    x=x.join(m.add_prefix(panel+'_'))
rr=x.rolling_pass
q=rr & (x.rolling_periods>=2)
x['rolling_conservative']=q
x['rolling_conservative_strict']=q & x.rolling_strict
x['hybrid_sensitivity']=b|q
common=d.robustness & d.spreading & d.multiplicity & x.family_marginal_waiting & x.family_individual_clock
x['common_original']=common&b
x['common_rolling']=common&q
x['common_both']=common&b&q
for col in ('primary_propensity','strict_propensity','rolling_conservative','rolling_conservative_strict','hybrid_sensitivity','spreading','multiplicity','robustness','four_horizons','eight_horizons','common_original','common_rolling','common_both'):
    fam[col+'_n']=x.loc[x[col]].groupby(F).size().reindex(fam.index,fill_value=0)
fam['characterized_n']=x.groupby(F).size().reindex(fam.index,fill_value=0)
save('family_ledger',fam.reset_index().drop(columns=['network_id','record_id']))
def by(col):
    tmp=x.assign(original=b,added=q&~b,lost=b&~q,rolling=q,hybrid=b|q,excluded=~b)
    t=tmp.groupby(col).agg(n=(F,'size'),families=(F,'nunique'),original=('original','sum'),excluded=('excluded','sum'),added=('added','sum'),lost=('lost','sum'),rolling=('rolling','sum'),hybrid=('hybrid','sum'))
    t['original_rate']=t.original/t.n
    t['rolling_rate']=t['rolling']/t.n
    return t.reset_index()
for col in ['domain','native_representation','reason','original_status',F]:save('by_'+col,by(col))
rows=[]
panels=dict(atlas=b|~b,original=b,original_strict=d.strict_propensity,excluded=~b,
            single5=x.single5_pass,single20=x.single20_pass,rolling_basic=rr,rolling=q,rolling_strict=q&x.rolling_strict,
            added=q&~b,lost=b&~q,hybrid=b|q,remaining=~(b|q),
            multiplicity=d.multiplicity,spreading=d.spreading,robustness=d.robustness,four_horizons=d.four_horizons,eight_horizons=d.eight_horizons,
            common_original=common&b,common_rolling=common&q,common_both=common&b&q)
for name,mask in panels.items():
    z=x[mask]
    rows.append(dict(panel=name,networks=len(z),families=z[F].nunique(),new_networks=(mask&~b).sum(),dropped=(b&~mask).sum(),
        new_families=len(set(z[F])-set(d[b][F])),lost_families=len(set(d[b][F])-set(z[F])),higher_order=z.native_representation.eq('native_higher_order').sum(),
        **{k:z[k].median() for k in ['verified_nodes','verified_events','block_distinct_timestamps','I5_tie_recurrence','F2_iet_burstiness','I4_hub_dominance']}))
save('coverage',pd.DataFrame(rows))
save('prefix',x.reset_index()[[ID,'prefix_check']])

def residual(t,col):
    xx=np.log10(t.nodes_trans.to_numpy(float).clip(min=2))
    y=t[col].to_numpy(float)
    valid=np.isfinite(xx)&np.isfinite(y)
    result=np.full_like(y,np.nan)
    if valid.sum()>=12 and y[valid].std()>=1.e-12:
        spline=SplineTransformer(n_knots=4,degree=3,include_bias=False).fit_transform(xx[valid,None])
        result[valid]=y[valid]-LinearRegression().fit(spline,y[valid]).predict(spline)
    return result
rob=joined('observation_robustness')
nat=rob.query("condition=='native'").set_index(ID)
alter=rob.query("condition=='op2_clip_2mu'").set_index(ID)
desc=[k for k in rob if k.startswith(('I','F')) and k[1:2].isdigit() and k!='I5_macro_split_stability']
assert len(desc)==17 and set(nat.index)&set(alter.index)==set(d[d.robustness].index)
spread=read(A/'refit_residual_mechanisms.csv').set_index(ID)
order=joined('ordering_bootstrap').query("status=='evaluated' and D_over_mu==10").set_index(ID)
assert set(spread.index)==set(x[d.spreading].index) and set(order.index)==set(x[d.multiplicity].index)
st=[];summary=[]
for name in ['atlas','common_original','common_rolling','common_both']:
    mask=panels[name]
    keys=x[mask&d.robustness].index.sort_values()
    w=weights(x.loc[keys]).to_numpy(float)
    for k in desc:
        aa,bb=residual(nat.loc[keys],k),residual(alter.loc[keys],k)
        valid=np.isfinite(aa)&np.isfinite(bb)
        rho=corr(rankdata(aa[valid]),rankdata(bb[valid]),w[valid])
        st.append(dict(panel=name,descriptor=k,n=valid.sum(),rho=rho))
    z=pd.DataFrame(st[-17:])
    row=dict(panel=name,robust_n=len(keys),timing=z[z.descriptor.str.startswith('F')].rho.median(),structure=z[z.descriptor.str.startswith('I')].rho.median())
    z=x[mask&d.spreading]
    m=spread.loc[z.index];w=weights(z)
    row['spread_n']=len(z)
    for col in ['delta_2hop','delta_sandwich_mid','delta_dmp']:
        row['corr_'+col]=corr(m.delta_mc,m[col],w)
    row['certificates']=m.certified_sign.abs().eq(1).sum()
    row['opposite']=(m.certified_sign*m.delta_mc<0).sum()
    z=x[mask&d.multiplicity]
    o=order.loc[z.index]
    row['ordering_n']=len(z)
    row['ordered']=np.average(o.emp_regime_full_m.isin(['orig_dominates_all_m','shuf_dominates_all_m']),weights=weights(z))
    ff=fam if name=='atlas' else fam[fam.index.isin(x[mask][F])]
    row['marginals']=ff.marginal_waiting.sum()
    for k in ['lognormal','pareto','gamma','weibull']:row[k]=ff.marginal_fit.eq(k).sum()
    row['clocks']=ff.individual_clock.sum()
    row['kappa']=ff.loc[ff.individual_clock,'kappa_node_mle_median'].median()
    summary.append(row)
save('matched_descriptors',pd.DataFrame(st))
save('matched_results',pd.DataFrame(summary))
print(pd.DataFrame(summary).round(4).to_string(index=False))
if (work/'scores').is_dir():
    scores=pd.concat([read(p) for p in sorted((work/'scores').glob('*.csv'))])
else:
    scores=read(work/'scores.csv').drop(columns=[F,'domain','primary_propensity','rolling_conservative'])
scores=scores.sort_values([ID,'panel'])
assert not scores.duplicated([ID,'panel']).any()
for tag in ('single5','single20','rolling'):
    ss=scores[scores.panel==tag].set_index(ID)
    wanted=x[x[tag+'_pass']&((~b) if tag!='rolling' else True)].index
    assert set(ss.index)==set(wanted),(tag,sorted(set(ss.index)^set(wanted)))
    x=x.join(ss.drop(columns='panel').add_prefix(tag+'_'))
save('scores',scores.merge(x[[F,'domain','primary_propensity','rolling_conservative']],left_on=ID,right_index=True))
x['interpretation']=np.select([q&b,q,b,rr,x.single20_pass,x.single5_pass],
    ['both','added_by_rolling','original_only','rolling_periods_insufficient','single20_only_or_single5','single5_only'],default='neither')
roll=folds.query("panel=='rolling'").groupby(ID)
for k in ['recurrent','fitted','competing']:
    x['rolling_max_'+k]=roll[k].max()
def explain(r):
    if r.rolling_conservative:return 'eligible'
    if r.prefix_n==0:return 'empty_prefix'
    if r.prefix_n<300:return 'too_few_valid_events'
    if r.rolling_test==0:return 'empty_test'
    if r.rolling_max_recurrent<2:return 'insufficient_recurrent_groups'
    if r.rolling_max_fitted<2:return 'insufficient_fitted_candidates'
    if r.rolling_max_competing<2:return 'insufficient_competing_groups'
    if r.rolling_eligible==0:return 'no_scored_events'
    return '+'.join(k for k,ok in [('coverage',r.rolling_coverage>=.005),('events',r.rolling_eligible>=50),('timestamps',r.rolling_timestamps>=20),('periods',r.rolling_periods>=2)] if not ok)
x['rolling_reason']=x.apply(explain,axis=1)
assert x.rolling_reason.eq('eligible').equals(q)
focus=['network_id','title',F,'domain','original_status','reason','original_candidate_coverage','original_events_scored','original_timestamps_scored','prefix_n','rolling_test','rolling_eligible','rolling_coverage','rolling_timestamps','rolling_periods','rolling_reason','interpretation','rolling_label','rolling_block_label','prior_passing_sweeps']
save('exclusion_review',x.loc[~b,focus].sort_values(['interpretation',F,'title']).reset_index())
save('ledger',x.reset_index())
save('exclusions',x[~b].reset_index())
save('additions',x[q&~b].reset_index())
results=[]
for style,name,mask in [
    ('original','original',b),('original','original_strict',d.strict_propensity),
    ('rolling','rolling_basic',rr),('rolling','rolling',q),('rolling','rolling_strict',q&x.rolling_strict),
    ('rolling','added',q&~b),('rolling','new_families',q&~x[F].isin(x[b][F])),
    ('hybrid','hybrid',b|q),('original','overlap_original',b&q),('rolling','overlap_rolling',b&q),
    ('original','common_original',common&b),('rolling','common_rolling',common&q),
    ('original','common_both_original',common&b&q),('rolling','common_both_rolling',common&b&q),
    ('original','original_no_wiki',b&x[F].ne('canonical:wikimedia')),('rolling','rolling_no_wiki',q&x[F].ne('canonical:wikimedia')),
    ('single5','added_single5',~b&x.single5_pass),('single20','added_single20',~b&x.single20_pass)]:
    for block in [False,True]:
        typ='block_label' if block else 'label'
        original=g['degk_coarse_classification' if block else 'degk_classification']
        label=original if style=='original' else original.where(b,x['rolling_'+typ]) if style=='hybrid' else x[style+'_'+typ]
        result=dict(panel=name,uncertainty='block' if block else 'timestamp',n=mask.sum(),families=x[mask][F].nunique())
        assert label[mask].notna().all()
        for cl in ['multiplicative','additive','inconclusive']:
            ind=label[mask].eq(cl)
            rates=ind.groupby(x[F]).mean()
            result[cl+'_n']=ind.sum()
            result[cl]=rates.mean()
            if cl=='multiplicative':result['lo'],result['hi']=boot(rates.to_numpy())
        results.append(result)
save('classifications',pd.DataFrame(results))
joint=pd.crosstab(g[b&q].degk_classification,x[b&q].rolling_label)
save('overlap_transitions',joint.reset_index())
print(pd.DataFrame(results).query("uncertainty=='timestamp'").iloc[:9].round(4).to_string(index=False))
print(joint)
