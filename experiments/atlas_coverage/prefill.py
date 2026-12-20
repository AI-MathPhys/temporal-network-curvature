"""Optional reverse-order pair computation for long arrival windows.

Run alongside horizons.py only in a private work directory with verified
metadata and unmodified arrays. Final assembly and adaptive Monte Carlo
always run in the original order. No raw events or ledgers are published.
"""
from horizons import *
from exp_atlas381_stage2_spreading import _select_matched_windows
import sqlite3
class Prefill(Ledger):
    def save(self,key,v):
        # Commit only a complete initial record and do not replace another worker's result.
        if not all(k in v for k in ('mc','dmp','exact')):return
        self.db.execute("insert or ignore into samples values (?,?)",(str(key),json.dumps(v,allow_nan=False)))
        self.db.commit()

@lru_cache(4)
def starts(folder,d):
    s=blocks(folder);m=json.loads((folder/'meta.json').read_bytes())
    w=_select_matched_windows(s[0][0],[t for t,_,_ in s[1:]],d*m['mu'],n_win=20,seed=h.SEED+int(d*100+h.P_PRIMARY*1000))
    assert len(w)==20
    # All windows must be active to preserve the published indexing.
    for t,ptr,f in s:
        lo=np.searchsorted(t,w)
        hi=np.searchsorted(t,w+d*m['mu'],'right')
        assert (hi-lo>=4).all() and (ptr[lo+1]>ptr[lo]).all()
    return w,m

def prefill(job):
    folder,d,j,k=job
    if (folder/f'd{d}.json').exists():return 0
    ledger=Prefill(folder/f'd{d}.sqlite',14400,True)
    try:
        rep=max(j-1,0)
        kind='orig' if j==0 else 'shuf'
        keys=[(kind,rep,k,c) for c in range(6)]
        if all(ledger.read(key) for key in keys):return 0
        w,m=starts(folder,d)
        t,ptr,f=blocks(folder)[j]
        t0=w[k]; end=d*m['mu']
        lo=np.searchsorted(t,t0);hi=np.searchsorted(t,t0+end,'right')
        tt=t[lo:hi]-t0
        pp=ptr[lo:hi+1]-ptr[lo]
        ff=f[ptr[lo]:ptr[hi]]
        first=max(1,int(np.searchsorted(tt,min(m['mu'],max(.25*end,1e-9)),side='right')))
        active=np.unique(ff[:pp[first]])
        done=0
        for key in reversed(keys):
            if ledger.read(key):continue
            seed=h.SEED+10007*rep+1009*k+key[3]
            source=int(np.random.default_rng(seed).choice(active))
            ledger.pair(key,tt,pp,ff,m['n'],end,source,seed,h.P_PRIMARY,2_000_000_000,8 if j else 15,False,False)
            done+=1
        return done
    finally:ledger.db.close()

if __name__=='__main__':
    work=Path(sys.argv[1])
    workers=int(sys.argv[2])
    # Prioritize the longest windows while forward workers process early settings.
    tasks=[]
    for rank in reversed(range(80)):
        for name,d in [('usgs-gccel-arrivals',200),('isc-ehb-arrivals',200),('usgs-gccel-arrivals',100),
                       ('isc-ehb-arrivals',100),('usgs-gccel-arrivals',50)]:
            if not (work/name/f'd{d}.json').exists():
                tasks.append((work/name,d,rank//20,rank%20))
    # Optional targeted pass for the largest arrival windows, starting at the middle.
    if '--middle' in sys.argv:
        tasks=[t for t in tasks if t[0].name=='usgs-gccel-arrivals' and t[1]==200 and 29<=t[2]*20+t[3]<=54]
        tasks.sort(key=lambda t:abs(41-t[2]*20-t[3]))
    if '--sap' in sys.argv:
        tasks=[(work/'relbench-sap-salt-erp',100,rank//20,rank%20) for rank in reversed(range(80))]
    if '--middle-arrivals' in sys.argv:
        tasks=[]
        for offset in (0,1,-1,2,-2,3,-3):
            for name,d,center in [('usgs-gccel-arrivals',200,25),('isc-ehb-arrivals',200,46),('usgs-gccel-arrivals',100,48)]:
                rank=center+offset
                tasks.append((work/name,d,rank//20,rank%20))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futures={pool.submit(prefill,t):t for t in tasks}
        for f in as_completed(futures):
            n=f.result()
            if n:
                folder,d,j,k=futures[f]
                print(folder.name,d,j,k,n,flush=True)
