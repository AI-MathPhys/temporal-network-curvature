"""Parity tests against archived cells and the original strict-time kernels."""
import sys
from horizons import *
from temporal_curvature.strict_time import temporal_dmp_si_strict,exact_twohop_and_bounds_strict
from temporal_curvature.strict_sparse import sparse_dmp,pair_slots
from temporal_curvature.strict_dense import dense_dmp,dense_exact,compact
from exp_atlas381_stage2_spreading import _select_matched_windows

def check_paths(folder,d):
    m=json.loads((folder/'meta.json').read_bytes())
    s=blocks(folder)
    window=d*m['mu']
    starts=_select_matched_windows(s[0][0],[t for t,_,_ in s[1:]],window,n_win=20,seed=h.SEED+int(d*100+200))
    errors=[]
    for nt,(t,ptr,f) in enumerate(s):
        t0=starts[0]
        lo=np.searchsorted(t,t0)
        hi=np.searchsorted(t,t0+window,'right')
        times=t[lo:hi]-t0
        ix=ptr[lo:hi+1]-ptr[lo]
        ids=f[ptr[lo]:ptr[hi]]
        first=max(1,int(np.searchsorted(times,min(m['mu'],max(.25*window,1e-9)),side='right')))
        active=np.unique(ids[:ix[first]])
        local,rank,n=compact(ids,m['n'])
        slots=pair_slots(ix,local,n)
        for c in range(2):
            src=int(np.random.default_rng(h.SEED+10007*max(0,nt-1)+c).choice(active))
            args=times,ix,ids,m['n'],window,src,.2,2_000_000_000
            ref=np.array([*exact_twohop_and_bounds_strict(*args),temporal_dmp_si_strict(*args)])
            args=times,ix,local,n,window,int(rank[src]),.2,2_000_000_000
            fast=np.array([*dense_exact(*args),dense_dmp(*args)])
            sparse=sparse_dmp(*args,*slots)
            np.testing.assert_allclose(fast,ref,rtol=1.e-10,atol=1.e-10,equal_nan=False)
            np.testing.assert_allclose(sparse,ref[-1],rtol=1.e-10,atol=1.e-10,equal_nan=False)
            errors.append(max(abs(fast-ref).max(),abs(sparse-ref[-1])))
    print(folder.name,d,len(errors),'draws, max absolute difference',max(errors),flush=True)

def compare(folder,d,tmp):
    key=json.loads((folder/'meta.json').read_bytes())[ID]
    r=read('horizon_ladder_curves').query("dataset_id==@key and D_over_mu==@d").iloc[0]
    s=blocks(folder)
    m=json.loads((folder/'meta.json').read_bytes())
    db=WindowLedger(tmp/(folder.name+str(d)+'.sqlite'),3600,False)
    try:
        rec=h._eval_single_condition(*s[0],m['n'],m['mu'],s[1:],d_mult=float(d),p=h.P_PRIMARY,n_win=20,n_src=6,
            mc_init=15,mc_max=45,rel_se_target=.02,seed=h.SEED,wall_deadline=None,track_memory=False,
            checkpoint=db,pair_limit=2_000_000_000)
    finally:db.db.close()
    assert rec['status']=='evaluated'
    cols=[k for k in r.index if k.startswith(('N_','N2_','delta_','certified_'))]
    error=max(abs(r[k]-rec[k]) for k in cols)
    for k in cols:np.testing.assert_allclose(rec[k],r[k],atol=1.e-10,rtol=1.e-10,equal_nan=False,err_msg=k)
    assert r.cert_outcome==rec['cert_outcome'] and r.all_checks_pass==rec['all_checks_pass']
    print(key,d,'archived cell matched',len(cols),'metrics, max absolute difference',error,flush=True)
if __name__=='__main__':
    work=Path(sys.argv[1])
    tmp=work.parent/'parity_horizons'; tmp.mkdir(exist_ok=True)
    for name in ['konect-edit-idwiktionary','cornell-temporal-hypergraphs-threads-stack-overflow']:
        compare(work/name,1,tmp)
    for name in ['konect-edit-idwiktionary','cornell-temporal-hypergraphs-threads-stack-overflow','uci-online-retail-ii','isc-ehb-arrivals']:
        check_paths(work/name,1)
