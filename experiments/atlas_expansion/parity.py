"""Check exact and message-passing recurrences on real, already observed windows."""
from pathlib import Path
import sys
import numpy as np
import pandas as pd
from prefetch import windows,s
from temporal_curvature.strict_dense import compact,dense_dmp,dense_exact
from temporal_curvature.strict_sparse import sparse_dmp,pair_slots

root,out=map(Path,sys.argv[1:])
rows=[]
for name in ["ocel-enron-email","uci-online-retail-ii","isc-ehb-arrivals","rescan-somar-blue-start"]:
    path=next((root/"inputs").rglob(name+".npz"))
    j,k,t,ptr,f,n,mu=next(windows(path,10,.2))
    active=np.unique(f[:ptr[max(1,np.searchsorted(t,mu,side="right"))]])
    local,rank,size=compact(f,n)
    slots=pair_slots(ptr,f,n)
    for i in range(3):
        seed=s.SEED+i
        u=int(np.random.default_rng(seed).choice(active))
        args=(t,ptr,f,n,10*mu,u,.2,10**9)
        ref=s.temporal_dmp_si_strict(*args)
        sparse=sparse_dmp(*args,*slots)
        np.testing.assert_allclose(ref,sparse,rtol=2e-11,atol=2e-10)
        item=dict(input_file=path.name,source_draw=i,sparse_dmp_abs_error=abs(ref-sparse))
        if size<=22000:
            sub=(t,ptr,local,size,10*mu,int(rank[u]),.2,10**9)
            dense=dense_dmp(*sub)
            np.testing.assert_allclose(ref,dense,rtol=2e-11,atol=2e-10)
            x=np.asarray(s.exact_twohop_and_bounds_strict(*args))
            y=np.asarray(dense_exact(*sub))
            np.testing.assert_allclose(x,y,rtol=2e-11,atol=2e-10)
            item.update(dense_dmp_abs_error=abs(ref-dense),exact_max_scaled_error=np.max(abs(y-x)/np.maximum(abs(x),1)))
        rows.append(item)
        print(item,flush=True)
df=pd.DataFrame(rows)
df.to_csv(out/"kernel_parity.csv",index=False,lineterminator="\n")
df.to_parquet(out/"kernel_parity.parquet",index=False)
