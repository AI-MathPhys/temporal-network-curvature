"""Resume the 23 timeout ladders from immutable published cells."""
import sys, json, shutil, hashlib, time, argparse, os
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor,as_completed
from functools import lru_cache
import numpy as np
import pandas as pd
import pyarrow as ar
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'experiments/theory_benchmarks'))
import exp_atlas381_stage5_crossovers as h
from exp_atlas_recovery import Ledger
from temporal_curvature.shards import compute_mu,timestamp_shuffle
D=root/'data'
ID='dataset_id'
def read(k):return pd.read_csv(D/('atlas381_'+k+'.csv'),low_memory=False)
def targets():
    x=read('crossovers').query("reason=='timeout_during_ladder'").set_index(ID)
    assert len(x)==23
    return x
def save(p,data):
    tmp=p.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,default=lambda v:v.item()))
    tmp.replace(p)
def prep(job):
    key,store,work,rel,budget,orig_size,known=job
    name=Path(rel).name
    folder=work/name[:-4]; folder.mkdir(exist_ok=True,parents=True)
    if (folder/'meta.json').exists():return
    p=folder/name
    source=store/(name+'.zst')
    if source.exists():
        with ar.input_stream(str(source),compression='zstd') as s,p.open('wb') as f:shutil.copyfileobj(s,f,4*1024**2)
    else:shutil.copyfile(store/rel,p)
    # ZIP storage can change the file size branch. Recreate the original loader's branch.
    if p.stat().st_size>200_000_000>=orig_size:
        with np.load(p,allow_pickle=False) as z:np.savez_compressed(folder/'compressed.npz',**{k:z[k] for k in z.files})
        p=folder/'compressed.npz'
    assert (p.stat().st_size>200_000_000)==(orig_size>200_000_000)
    a=h.load_fast_contiguous_csr(p,max_events=budget)
    t,ptr,f=np.array(a['time'],float),np.array(a['ptr'],np.int64),np.array(a['flat'],np.int64)
    n=int(a['n']);mu=float(compute_mu(t,ptr,f))
    assert mu>0 and np.isfinite(mu)
    for row in known:
        assert (row['block_nodes'],row['block_events'],row['event_budget_used'])==(n,len(t),budget),(name,n,len(t))
    for i,triple in enumerate([(t,ptr,f)]+[timestamp_shuffle(t,ptr,f,seed=h.SEED+7+101*r) for r in range(3)]):
        for j,arr in enumerate(triple):np.save(folder/f'{i}_{j}.npy',arr)
    meta=dict(dataset_id=key,n=n,events=len(t),budget=budget,mu=mu,span=float(t[-1]-t[0]),known=[int(r['D_over_mu']) for r in known],
              sha256=hashlib.sha256(t.tobytes()+ptr.tobytes()+f.tobytes()).hexdigest())
    save(folder/'meta.json',meta)
    return key,round(meta['span']/mu,2),n
@lru_cache(2)
def blocks(folder):
    return [tuple(np.load(folder/f'{i}_{j}.npy',mmap_mode='c') for j in range(3)) for i in range(4)]
class WindowLedger(Ledger):
    """Sparse repeated-contact storage for small groups with many distinct nodes."""
    def pair(self,key,t,ptr,flat,n,deadline,source,seed,p,limit,init,group,legacy):
        from temporal_curvature.strict_sparse import pair_slots,sparse_dmp
        from temporal_curvature.strict_dense import compact,dense_exact
        from temporal_curvature.strict_time import exact_twohop_and_bounds_strict
        rec=self.read(key)
        assert not group and not legacy
        if getattr(self,'last_ptr',None) is not ptr:
            self.last_ptr=ptr
            self.local,self.rank,self.size=compact(flat,n)
            self.slots=pair_slots(ptr,self.local,self.size)
        src=int(self.rank[source])
        args=t,ptr,self.local,self.size,deadline,src,p,limit
        # Conservative bound on the dense exact workspace for one source.
        lengths=np.diff(ptr)
        direct=np.minimum(len(flat),np.sum(lengths[np.searchsorted(ptr[1:],np.flatnonzero(self.local==src),side='right')]))
        exact=dense_exact if direct*self.size<30_000_000 else exact_twohop_and_bounds_strict
        self.run(key,rec,'exact',exact,*args)
        self.run(key,rec,'dmp',sparse_dmp,*args,*self.slots)
        return super().pair(key,t,ptr,flat,n,deadline,source,seed,p,limit,init,group,legacy)

def run(job):
    folder,d,mode=job
    m=json.loads((folder/'meta.json').read_text())
    dest=folder/f'd{d}.json'
    if dest.exists():return
    t0=time.perf_counter()
    s=blocks(folder)
    if mode=='sparse':
        ledger=WindowLedger(folder/f'sparse{d}.sqlite',14400,False)
    else:
        ledger=Ledger(folder/f'd{d}.sqlite',14400,True)
    try:
        r=h._eval_single_condition(*s[0],m['n'],m['mu'],s[1:],d_mult=float(d),p=h.P_PRIMARY,n_win=20,n_src=6,
            mc_init=15,mc_max=45,rel_se_target=.02,seed=h.SEED,wall_deadline=None,
            track_memory=False,checkpoint=ledger,pair_limit=2_000_000_000)
    finally:ledger.db.close()
    save(dest,r)
    return folder.name,d,r['status'],r.get('reason'),round(time.perf_counter()-t0,2)
def main():
    a=argparse.ArgumentParser()
    a.add_argument('store',type=Path);a.add_argument('work',type=Path);a.add_argument('--workers',type=int,default=6)
    a.add_argument('--prep',action='store_true')
    a.add_argument('--mode',choices=['all','sparse','arrivals'],default='all')
    args=a.parse_args()
    x=targets()
    y=read('eligibility').set_index(ID).loc[x.index]
    z=read('horizon_ladder_curves')
    if args.prep:
        tasks=[(key,args.store,args.work,r.local_npz_relpath,int(x.at[key,'event_budget_used']),r.shard_size_bytes,z[z[ID]==key].to_dict('records')) for key,r in y.iterrows()]
        fn=prep
    else:
        tasks=[]
        for p in args.work.glob('*/meta.json'):
            m=json.loads(p.read_text())
            ds=[int(d) for d in h.HORIZON_LADDER if m['span']>=d*m['mu']*1.02 and d not in m['known']]
            for i,d in enumerate(ds):
                if not (p.parent/f'd{d}.json').exists():tasks.append((i+len(m['known']),d,p.parent))
        assert len(list(args.work.glob('*/meta.json')))==len(x)
        if args.mode=='arrivals':
            tasks=[(p,d,'arrivals') for _,d,p in sorted(tasks,reverse=True) if 'arrivals' in p.name and d>=100]
        else:
            tasks=[(p,d,'sparse' if p.name.startswith(('konect-','ocel-enron','cornell-')) else 'dense') for _,d,p in sorted(tasks)]
            if args.mode=='sparse':tasks=[j for j in tasks if j[2]=='sparse']
        fn=run
    print('jobs',len(tasks),flush=True)
    failures=[]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        todo={pool.submit(fn,j):j[0] for j in tasks}
        for fut in as_completed(todo):
            try:
                value=fut.result()
                if value:print(value,flush=True)
            except Exception as ex:
                failures.append((str(todo[fut]),repr(ex)))
    if failures:raise RuntimeError(failures)
if __name__=='__main__':main()
