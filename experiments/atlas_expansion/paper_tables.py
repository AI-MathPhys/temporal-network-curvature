"""Recalculate manuscript denominators. Usage: python paper_tables.py DATA OUTPUT."""
from pathlib import Path
import sys
import numpy as np
import pandas as pd
from sklearn.metrics import adjusted_rand_score
data,out=map(Path,sys.argv[1:])
out.mkdir(exist_ok=True,parents=True)
ID='dataset_id'
F='canonical_family_id'
repair=['snap:act-mooc','sociopatterns:high-school-dynamic-contact-networks']
def base(k):return pd.read_csv(data/('atlas381_'+k+'.csv'),low_memory=False)
def read(k):return pd.read_parquet(data/'atlas_expansion'/(k+'.parquet'))
def join(k,old=None,add=None):
    if old is None:old=base(k)
    if add is None:add=read('new_'+k)
    return pd.concat([old[~old[ID].isin(repair)],add[add.is_reference_view]],ignore_index=True)
def write(name,d):
    d=d.reset_index(drop=True)
    d.to_csv(out/(name+'.csv'),index=False,lineterminator='\n')
    d.to_parquet(out/(name+'.parquet'),index=False)
def weights(d):return 1/d.groupby(F)[ID].transform("size")
def corr(a,b,w):
    cov=np.cov(a,b,aweights=w)
    return cov[0,1]/np.sqrt(cov[0,0]*cov[1,1])
def ci(x):
    rng=np.random.default_rng(20261219)
    return np.quantile(rng.choice(np.asarray(x),(4000,len(x))).mean(1),[.025,.975])
p=read('expanded_primary')
grid=join('spreading',read("completed_spreading"))
g=grid[grid.status.eq('evaluated')].copy()
assert not g.duplicated([ID,'D_over_mu','p']).any() and len(p)==354
assert set(g[g.is_primary][ID])==set(p[ID])
def cert(d):
    return (d.N2_exact_shuf>d.N_ub_tight_orig).astype(int)-(d.N2_exact_orig>d.N_ub_tight_shuf).astype(int)
cs=[]
for (D,prob),grp in g.groupby(['D_over_mu','p']):
    s=cert(grp)
    assert (s==grp.certified_sign).all()
    cs.append([D,prob,len(s),s.ne(0).sum(),((s*grp.delta_mc<0)).sum(),(~grp.all_checks_pass.astype(bool)).sum()])
family=p.groupby(F).mean(numeric_only=True)
s=cert(family)
assert ((family.N_mc_shuf-family.N_mc_orig)*s<0).sum()==0 and s.ne(0).sum()==36
certs=pd.DataFrame(cs,columns='D p n certified opposite flags'.split())
write('certificates',certs)
print(certs.to_string(index=False))
write('family_certificates',family[['N2_exact_orig','N2_exact_shuf','N_ub_tight_orig','N_ub_tight_shuf','N_mc_orig','N_mc_shuf']].assign(certified_sign=s).reset_index())
o=join('ordering_bootstrap').query("status=='evaluated'").copy()
o['ordered']=o.emp_regime_full_m.isin(['orig_dominates_all_m','shuf_dominates_all_m'])
o['crossing']=o.emp_regime_full_m.eq('crossing_spectra')
o['supported']=o.stat_supported_regime.isin(['stat_orig_dom','stat_shuf_dom'])
orders=[]
for h,d in o.groupby('D_over_mu'):
    f=d.groupby(F)[['ordered','crossing','supported']].mean()
    orders.append([h,len(d),len(f),d.ordered.mean(),d.crossing.mean(),d.supported.mean(),*f.mean(),*ci(f.ordered)])
order=pd.DataFrame(orders,columns='D n families ordered crossing supported fam_order fam_cross fam_support lower upper'.split())
write('ordering',order)
print(order.round(4).to_string(index=False))
m=join("multiplicity").query("D_over_mu==10 and status=='evaluated'")
assert len(m)==354
# Use the grid available for all historical streams. Keep the original eight-probability study separate.
rows=[]
for label,z in [('all',m),('concentrated',m[m.dL_m1>.02])]:
    for r in range(1,5):
        for b in [2,10,20,50,70]:
            x=z[f'd_eta_r{r}_p{b:02d}'].dropna()
            rows.append([label,r,b/100,len(x),(x>1e-12).mean(),x.median()])
write("responses",pd.DataFrame(rows,columns="cohort hits p n positive median".split()))
print("concentrated",sum(m.dL_m1>.02))
x=join("crossovers")
before_recovery=x[x.n_horizons_evaluated>=4].copy()
recovery=data/'atlas_coverage'
repaired=pd.read_parquet(recovery/'recovered_crossovers.parquet')
assert set(x.loc[x.reason.eq('timeout_during_ladder'),ID])==set(repaired[ID]) and len(repaired)==23
x=pd.concat([x[~x[ID].isin(repaired[ID])],repaired],ignore_index=True)
h=pd.concat([join("horizon_ladder_curves"),pd.read_parquet(recovery/'additional_curves.parquet')],ignore_index=True)
assert not h.duplicated([ID,'D_over_mu']).any()
assert x.set_index(ID).n_horizons_evaluated.eq(h.groupby(ID).size().reindex(x[ID],fill_value=0)).all()
x=x[x.n_horizons_evaluated>=4]
assert len(x)==354 and set(x[ID])==set(p[ID])
assert x.has_all_8_horizons.sum()==73
h=h[h[ID].isin(x[ID])]
write('trajectory_grid',h[[ID,F,'D_over_mu','delta_mc','delta_dmp','delta_2hop','delta_cap4']].merge(x[[ID,'has_all_8_horizons','obs_regime']],on=ID,validate="many_to_one"))
assert len(h[h[ID].isin(x[x.has_all_8_horizons][ID])])==73*8
# Keep the historical denominator and the newly recovered trajectories visible.
regime_rows=[]
for stage,frame in [('before_recovery',before_recovery),('recovered_only',repaired),('updated',x)]:
    for panel,z in [('at_least_four',frame),('all_eight',frame[frame.has_all_8_horizons])]:
        w=weights(z)
        for regime,group in z.groupby('obs_regime'):
            regime_rows.append([stage,panel,regime,len(group),len(z),z[F].nunique(),len(group)/len(z),w.loc[group.index].sum()/w.sum()])
write('trajectory_regimes',pd.DataFrame(regime_rows,columns='stage panel regime count networks families share family_share'.split()))
write('trajectory_classifications',x[[ID,F,'n_horizons_evaluated','has_all_8_horizons','obs_regime','obs_has_forward',
    'obs_has_reverse','obs_Dstar','obs_Dstar_ci_lo','obs_Dstar_ci_hi','exact2hop_Dstar','cap4_Dstar','dmp_Dstar']])
mech=read('refit_residual_mechanisms')
rows=[]
for name,z in mech.groupby('learned_validity_regime'):
    rows.append([name,len(z),z[F].nunique(),abs(z.delta_mc-z.delta_2hop).median(),corr(z.delta_mc,z.delta_2hop,weights(z)),z.certified_sign.ne(0).mean(),z.delta_mc.corr(z.delta_2hop)])
reg=pd.DataFrame(rows,columns="regime n families median fam_r certified r".split())
print(reg.round(4).to_string(index=False))
write("regimes",reg)
gp=join("group_propensity")
rows=[]
for label,q in [('baseline',gp),('expanded',join('group_propensity',base('group_propensity').filter(regex='^expanded_|^dataset_id$|^canonical_family_id$').rename(columns=lambda k:k.removeprefix("expanded_")),read("propensity_selected")))]:
    for key in ('qual_primary_0p5_50_20','qual_strict_2p0_100_50'):
        z=q[q[key].eq(True)]
        rows.append([label,key,len(z),z[F].nunique(),*[np.average(z.degk_classification.eq(g),weights=weights(z)) for g in ['multiplicative','additive','inconclusive']]])
prop=pd.DataFrame(rows,columns="budget rule n families multiplicative additive inconclusive".split())
print(prop.round(4).to_string(index=False))
write("propensity",prop)
for k,z in p.groupby('native_representation'):
    print(k,len(z),z[F].nunique(),[round(corr(z.delta_mc,z[col],weights(z)),4) for col in ['delta_2hop','delta_cap4','delta_dmp']])
clock=pd.read_csv(data/'val4_individual_clocks_fig1b.csv')
cl=read("clocks")
cl=cl[~cl.stream.isin(['school2012','mawi_flow'])]
clk=pd.concat([clock[~clock[F].isin(cl[F])],cl],ignore_index=True)
clk=clk.query("status=='ok'")
print("clocks",len(clk),clk[F].nunique(),clk[['kappa_node_mle_median','kappa_pooled_raw_mle']].median().to_dict())
assert len(clk)==158 and clk[F].is_unique
write('family_clocks',clk[[F,ID,'clock_group','n_fitted_entities','kappa_node_mle_median','kappa_pooled_raw_mle']])
rows=[]
for name,z in clk.groupby("clock_group"):
    v=z.kappa_node_mle_median
    low,high=np.quantile(np.median(np.random.default_rng(20261219).choice(v.to_numpy(),(4000,len(v))),axis=1),[.025,.975])
    rows.append([name,len(v),z.n_fitted_entities.sum(),v.median(),low,high])
c=pd.DataFrame(rows,columns='group n entities median lo hi'.split())
write("clock_groups",c)
print(c.round(3).to_string(index=False))
geometry=read('refit_geometry')
print("ARI",adjusted_rand_score(geometry.leiden_k9,geometry.louvain_k9))
assert x[ID].is_unique and x[F].nunique()==154
common=x[['obs_Dstar','exact2hop_Dstar','cap4_Dstar','dmp_Dstar']].gt(0).all(axis=1)
common &= x.filter(regex='_has_forward$').eq(1).all(axis=1)
rows=[]
for model in ['exact2hop','cap4','dmp']:
    obs=x.obs_has_forward.eq(1)
    pred=x[model+'_has_forward'].eq(1)
    recall=pred[obs].mean()
    own=x.obs_Dstar.gt(0)&x[model+'_Dstar'].gt(0)
    own &= obs&pred
    a,b=np.log10(x.obs_Dstar),np.log10(x[model+'_Dstar'])
    rows.append([model,obs[pred].mean(),recall,(recall+1-pred[~obs].mean())/2,own.sum(),a[own].corr(b[own]),
                 abs(a-b)[own].mean(),common.sum(),a[common].corr(b[common]),10**abs(a-b)[common].median()])
ct=pd.DataFrame(rows,columns='method precision recall balanced own_n own_r mae_dex common_n common_r median_factor'.split())
write('crossing_detection',ct)
print(ct.round(4).to_string(index=False))
st=read('stability').query("panel=='expanded'").copy()
st=st[st.measure.str.match('^(F[1-8]|I[1-9])_')&st.measure.ne('I5_macro_split_stability')]
for k,part in st.groupby('condition'):
    assert len(part)==(16 if k.startswith('op3_union') else 17)
    if k=='op3_union_2mu':print('union includes',part.measure.tolist())
st=st.groupby(['condition',st.measure.str[0].rename('class')]).rho_of_family_means.median().unstack()
write('stability_medians',st.reset_index())
print(st.round(4))
print("saturation split",mech.loc[mech.mech_ho_frontier_max>3.206490480096229,'mech_finite_sat_2hop'].median())
print("primary signs",p.certified_sign.value_counts().to_dict())
rob=join('observation_robustness')
nat=rob.query("condition=='native'").set_index(ID)
rows=[]
for cond,t in rob.groupby('condition'):
    if cond=='native':continue
    a=t.set_index(ID)
    z=nat.join(a[['delta_mc','certified_sign']],rsuffix='_operator',how='inner')
    valid=z.dropna(subset=['delta_mc','delta_mc_operator'])
    both=valid[(valid.certified_sign.abs()==1)&(valid.certified_sign_operator.abs()==1)]
    rows.append([cond,len(z),z[F].nunique(),len(valid),valid[F].nunique(),(np.sign(valid.delta_mc)==np.sign(valid.delta_mc_operator)).mean(),
                 len(both),(both.certified_sign==both.certified_sign_operator).sum()])
rb=pd.DataFrame(rows,columns='condition n families dyn_n dyn_families network_sign both_cert same_cert'.split())
write('matched_operators',rb)
print(rb.query("dyn_n>0 or condition=='op3_union_2mu'").to_string(index=False))
for col in ('delta_1hop','delta_tree'):
    print(col,p.delta_mc.corr(p[col]),corr(p.delta_mc,p[col],weights(p)))
# Match stage 6 and stage 7 without importing the graph or simulation runtime.
from sklearn.preprocessing import SplineTransformer
from sklearn.linear_model import LinearRegression
from scipy.stats import rankdata
def adjusted_table(raw):
    native=raw[raw.condition.eq('native')].set_index(ID)
    cols=[k for k in raw if k.startswith(('I','F')) and k[1:2].isdigit() and k!='I5_macro_split_stability']
    assert len(cols)==17
    def residual(t,col):
        x=np.log10(t.nodes_trans.to_numpy(float).clip(min=2))
        y=t[col].to_numpy(float)
        valid=np.isfinite(x)&np.isfinite(y)
        result=np.full_like(y,np.nan)
        if valid.sum()>=12 and y[valid].std()>=1.e-12:
            spline=SplineTransformer(n_knots=4,degree=3,include_bias=False).fit_transform(x[valid,None])
            result[valid]=y[valid]-LinearRegression().fit(spline,y[valid]).predict(spline)
        return result
    rows=[]
    for cond,part in raw[raw.condition.ne('native')].groupby('condition'):
        b=part.set_index(ID)
        keys=sorted(set(b.index)&set(native.index))
        a,b=native.loc[keys],b.loc[keys]
        w=1/a[F].map(a[F].value_counts()).to_numpy(float)
        for col in cols:
            x,y=residual(a,col),residual(b,col)
            ok=np.isfinite(x)&np.isfinite(y)
            rho=corr(rankdata(x[ok]),rankdata(y[ok]),w[ok]) if ok.sum()>=5 else np.nan
            rows.append([cond,col,col[0],len(keys),a[F].nunique(),rho])
    table=pd.DataFrame(rows,columns='condition descriptor group n families rho'.split())
    return table,table.groupby(['condition','group']).rho.median().unstack().reset_index()
# Validate the code path on the original published cohort.
_,historical=adjusted_table(base('observation_robustness'))
# The historical summary put an auxiliary split-stability column in timing.
# Compare like with like by restricting both runs to the 17 named descriptors.
prior=base('observation_robustness_descriptors')
prior=prior[(prior.condition=='op2_clip_2mu') & (prior.descriptor!='I5_macro_split_stability')]
reference=prior.groupby(prior.descriptor.str[0]).rho_size_adj_spline_famw.median()
print('Historical, published columns vs recalculated',reference.to_dict(),historical.set_index('condition').loc['op2_clip_2mu'].to_dict())
assert np.allclose(historical.set_index('condition').loc['op2_clip_2mu',['I','F']],reference[['I','F']],atol=.00051)
features,adj=adjusted_table(rob)
write('adjusted_descriptors',features)
write('adjusted_stability',adj)
print(adj.round(5).to_string(index=False))
rows=[]
y=p.delta_mc.to_numpy()
w=weights(p).to_numpy()
fams=p[F].to_numpy()
units=[np.flatnonzero(fams==fid) for fid in np.unique(fams)]
for col in ('delta_1hop','delta_tree'):
    x=p[col].to_numpy()
    rng=np.random.default_rng(20261212)
    bs=[]
    for _ in range(1000):
        ii=np.concatenate([units[k] for k in rng.integers(0,len(units),len(units))])
        bs.append(corr(y[ii],x[ii],w[ii]))
    r2=1-np.average((x-y)**2,weights=w)/np.average((y-np.average(y,weights=w))**2,weights=w)
    ba=np.mean([np.average(x[j]*y[j]>0,weights=w[j]) for j in [y>.02,y<-.02]])
    rows.append([col,np.corrcoef(x,y)[0,1],corr(y,x,w),*np.quantile(bs,[.025,.975]),np.average(abs(x-y),weights=w),r2,ba])
extra=pd.DataFrame(rows,columns='model net_r famw_r famw_r_ci_lo famw_r_ci_hi famw_mae famw_r2 famw_bal_acc'.split())
write('local_baselines',extra)
print(extra.round(5).to_string(index=False))
