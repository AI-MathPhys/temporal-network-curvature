"""Independent public checks without access to the licensed event streams."""
import pandas as pd
import numpy as np
from pathlib import Path
root=Path(__file__).resolve().parents[2]
data=root/'data'
here=data/'atlas_coverage'
s=root/'supplementary_data_1'
c=data/'atlas_consolidated'
def read(k,folder=here):
    z=pd.read_csv(folder/(k+'.csv'),float_precision='round_trip',low_memory=False)
    if (folder/(k+'.parquet')).exists():
        t=pd.read_parquet(folder/(k+'.parquet'))
        for col,dtype in t.dtypes.items():
            if str(dtype) in ('Int64','boolean'):
                z[col]=z[col].astype(dtype)
        pd.testing.assert_frame_equal(z,t,check_dtype=False,rtol=1e-12,atol=1e-12)
    return z
def joined(k):
    old=read('atlas381_'+k,data)
    refresh=read('new_'+k,data/'atlas_expansion')
    return pd.concat([old[~old.dataset_id.isin(['snap:act-mooc','sociopatterns:high-school-dynamic-contact-networks'])],
                      refresh[refresh.is_reference_view]],ignore_index=True)
key=['dataset_id','D_over_mu']
x=joined('crossovers')
h=joined('horizon_ladder_curves')
r=read('recovered_crossovers')
new=read('additional_curves')
m=read('horizon_recovery')
a=read('attempts')
assert set(x.loc[x.reason=='timeout_during_ladder','dataset_id'])==set(r.dataset_id)==set(m.dataset_id)
assert len(x)==387 and len(r)==len(m)==23 and x.dataset_id.is_unique
assert len(a)==184 and not a.duplicated(key).any() and a.groupby('dataset_id').size().eq(8).all()
assert set(a.D_over_mu)=={1,2,5,10,20,50,100,200}
assert a.outcome.value_counts().to_dict()==dict(evaluated=86,retained=50,insufficient_span=41,statistically_ineligible=7)
assert (a.D_over_mu*1.02>a.dataset_id.map(m.set_index('dataset_id').span_over_mu)).equals(a.outcome.eq('insufficient_span'))
assert not pd.concat([h,new]).duplicated(key).any()
assert len(new)==86 and new.seed.eq(20261212).all() and new.p.eq(.2).all()
assert a.query("outcome=='evaluated'").set_index(key).index.sort_values().equals(new.set_index(key).index.sort_values())
z=pd.concat([x[~x.dataset_id.isin(r.dataset_id)],r],ignore_index=True).set_index('dataset_id')
full=pd.concat([h,new],ignore_index=True)
assert z.n_horizons_evaluated.eq(full.groupby('dataset_id').size().reindex(z.index,fill_value=0)).all()
assert z.n_horizons_evaluated.ge(4).equals(z.status.eq('evaluated'))
assert z.n_horizons_evaluated.eq(8).equals(z.has_all_8_horizons)
before=x[x.n_horizons_evaluated>=4]
after=z[z.n_horizons_evaluated>=4]
ledger=read('ledger').set_index('dataset_id')
assert set(after.index)==set(ledger.index[ledger.four_horizons])==set(ledger.index[ledger.spreading])
assert set(after.index[after.has_all_8_horizons])==set(ledger.index[ledger.eight_horizons])
assert not ledger.horizon_reason.eq('timeout_during_ladder').any()
grid=read('trajectory_grid',c)
assert not grid.duplicated(key).any()
expected=full[full.dataset_id.isin(after.index)].merge(after[['has_all_8_horizons','obs_regime']],left_on='dataset_id',right_index=True)
pd.testing.assert_frame_equal(grid.set_index(key).sort_index(),expected[grid.columns].set_index(key).sort_index(),check_dtype=False,rtol=1e-12,atol=1e-12)
assert len(grid)==len(h[h.dataset_id.isin(before.dataset_id)])+136
ladder=read('ladder',c/'figure_inputs').set_index('D_over_mu')
for d,z0 in grid.groupby('D_over_mu'):
    bal=z0[z0.has_all_8_horizons]
    assert list(ladder.loc[d])==[len(z0),z0.delta_mc.gt(0).sum(),len(bal),bal.delta_mc.gt(0).sum()]
classes=read('trajectory_classifications',c).set_index('dataset_id')
pd.testing.assert_frame_equal(classes.sort_index(),after[classes.columns].sort_index(),
                              check_dtype=False,rtol=1e-12,atol=1e-12)
crossings=read('crossing_detection',c).set_index('method')
assert set(crossings.index)=={'exact2hop','cap4','dmp'}
def forward(method):
    return after[method+'_has_forward'].eq(1) & after[method+'_Dstar'].gt(0)
common=forward('obs')
for method,row in crossings.iterrows():
    assert row.own_n==(forward('obs') & forward(method)).sum()
    common=common & forward(method)
assert crossings.common_n.eq(common.sum()).all()
regimes=read('trajectory_regimes',c)
for label,frame in [('before_recovery',before),('updated',after),('recovered_only',r)]:
    for name,g in [('at_least_four',frame),('all_eight',frame[frame.has_all_8_horizons])]:
        result=regimes[(regimes.stage==label)&(regimes.panel==name)].set_index('regime')
        assert result['count'].to_dict()==g.obs_regime.value_counts().to_dict()
        assert result.networks.eq(len(g)).all() and result.families.eq(g.canonical_family_id.nunique()).all()
        fractions=pd.crosstab(g.canonical_family_id,g.obs_regime,normalize='index').mean()
        np.testing.assert_allclose(result.family_share,fractions.loc[result.index],rtol=1e-12)
        np.testing.assert_allclose(result.share,result['count']/len(g),rtol=1e-12)
        print(label,name,len(g),g.canonical_family_id.nunique(),g.obs_regime.value_counts().to_dict())
print('Numerical flags by provenance',(~h.all_checks_pass).sum(),(~new.all_checks_pass).sum())
print('All published joins verified')
