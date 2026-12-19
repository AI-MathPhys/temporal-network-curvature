"""Optional reverse-order precomputation of initial draws in a recovery ledger.
Use only with an initialized, digest-matched ledger. Final estimates are always
assembled in forward order by exp_atlas_recovery, including adaptive draws.
"""
import sys,hashlib,os,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"theory_benchmarks"))
from exp_atlas_recovery import Ledger
import psutil
import exp_atlas381_stage2_spreading as s, numpy as np
from pathlib import Path
def windows(path,d=100,p=.2):
 x=s.load_fast_contiguous_csr(path,150000)
 t,ptr,f=x['time'],x['ptr'],x['flat']
 mu=s.compute_mu(t,ptr,f)
 streams=[(t,ptr,f)]+[s.timestamp_shuffle(t,ptr,f,seed=s.SEED+7+101*r) for r in range(3)]
 w=s._select_matched_windows(t,[a[0] for a in streams[1:]],d*mu,n_win=20,seed=s.SEED+int(d*100+p*1000))
 for j,(tt,pp,ff) in enumerate(streams[:4 if (d,p)==(10,.2) else 3]):
  for k,t0 in enumerate(w):
   lo=np.searchsorted(tt,t0)
   hi=np.searchsorted(tt,t0+d*mu,side='right')
   yield j,k,tt[lo:hi]-t0,pp[lo:hi+1]-pp[lo],ff[pp[lo]:pp[hi]],x['n'],mu

def main(root,name,d,p,rank,workers):
 path=next((root/'inputs').rglob(name+'.npz'))
 out=root/'results'/name
 with path.open('rb') as f:
  assert hashlib.file_digest(f,'sha256').hexdigest()==(out/'input.sha256').read_text()
 file=out/f'D{d}_p{round(p*100)}.sqlite'
 ledger=Ledger(file,24000,True)
 primary=(d,p)==(10,.2)
 assert not primary or name=='rescan-somar-blue-start'
 jobs=list(windows(path,d,p))
 assert len(jobs)==(80 if primary else 60)
 for idx in range(len(jobs)-1-rank,-1,-workers):
  if file.with_suffix('.json').exists():break
  j,k,t,ptr,f,n,mu=jobs[idx]
  rep=max(0,j-1)
  kind='shuf' if j else 'orig'
  first=max(1,int(np.searchsorted(t,min(mu,max(.25*d*mu,1e-9)),side='right')))
  active=np.unique(f[:ptr[first]])
  if 'mc' in ledger.read((kind,rep,k,0)):break
  print(j,k,flush=True)
  for c in reversed(range(6)):
   while psutil.virtual_memory().available<8e9:time.sleep(5)
   seed=s.SEED+10007*rep+1009*k+c
   src=int(np.random.default_rng(seed).choice(active))
   key=(kind,rep,k,c)
   if ledger.read(key):continue
   ledger.pair(key,t,ptr,f,n,d*mu,src,seed,p,10**9,8 if j else (20 if primary else 12),primary,primary)

if __name__=='__main__':
 main(Path(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]))
