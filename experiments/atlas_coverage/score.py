"""Reference degree-matched comparison for dyadic additions. No event thinning."""
from support import *
import sys
from numba import njit
sys.path.insert(0,str(ROOT/'experiments/theory_benchmarks'))
import exp_atlas_wide_group_propensity as ref
edges=ref.REL

@njit(cache=True)
def compute(t,persons,ng,train,lo,hi,pair,weight,target):
    last=np.full(ng,-np.inf)
    count=np.zeros(ng)
    for i in range(train):
        for v in persons[i]:
            if v>=0 and last[v]<t[i]:
                last[v]=t[i]; count[v]+=1
    assert count.min()>=6
    scale=max(t[train-1]-t[0],1.)/count
    last[:]=-np.inf
    num=np.full((ng,14),.5); den=num.copy()
    for i in range(train):
        for v in persons[i]:
            if v<0 or last[v]==t[i]:continue
            if np.isfinite(last[v]):
                x=(t[i]-last[v])/scale[v]
                for b in range(14):
                    den[v,b]+=min(x,edges[b+1])-edges[b]
                    if x<edges[b+1]:
                        num[v,b]+=1;break
            last[v]=t[i]
    for v in range(ng):
        x=(t[train-1]-last[v])/scale[v]
        for b in range(14):
            den[v,b]+=min(x,edges[b+1])-edges[b]
            if x<edges[b+1]:break
    rates=np.clip(num/den,1e-6,50.)
    for i in range(train,lo):
        for v in persons[i]:
            if v>=0:last[v]=t[i]
    hz=np.empty(ng); out=np.empty(hi-lo); i=lo; nt=0; ne=0
    while i<hi:
        j=i;nev=0
        while j<hi and t[j]==t[i]:
            if target[j]>=0:nev+=1
            j+=1
        if nev>0:
            for v in range(ng):
                x=max(t[i]-last[v],1e-9)/scale[v]
                b=0
                while x>=edges[b+1]:b+=1
                hz[v]=rates[v,b]
            prod=0.;add=0.;raw=0.
            for g in range(len(pair)):
                a,b=hz[pair[g,0]],hz[pair[g,1]]
                prod+=weight[g]*a*b
                add+=weight[g]*.25*(a+b)*(a+b)
            for k in range(i,j):
                g=target[k]
                if g>=0:
                    a,b=hz[pair[g,0]],hz[pair[g,1]]
                    raw+=np.log(4*a*b/((a+b)*(a+b)))
            out[nt]=raw/nev+np.log(add/prod)
            nt+=1;ne+=nev
        for k in range(i,j):
            for v in persons[k]:
                if v>=0:last[v]=t[i]
        i=j
    return out[:nt],ne

@njit(cache=True)
def higher(t,persons,ng,train,lo,hi,flat,ptr,weight,target,offset,orders,pos):
    last=np.full(ng,-np.inf)
    count=np.zeros(ng)
    for i in range(train):
        for v in persons[pos[i]:pos[i+1]]:
            if v>=0 and last[v]<t[i]:
                last[v]=t[i]; count[v]+=1
    assert count.min()>=6
    scale=max(t[train-1]-t[0],1.)/count
    last[:]=-np.inf
    num=np.full((ng,14),.5); den=num.copy()
    for i in range(train):
        for v in persons[pos[i]:pos[i+1]]:
            if v<0 or last[v]==t[i]:continue
            if np.isfinite(last[v]):
                x=(t[i]-last[v])/scale[v]
                for b in range(14):
                    den[v,b]+=min(x,edges[b+1])-edges[b]
                    if x<edges[b+1]:
                        num[v,b]+=1;break
            last[v]=t[i]
    for v in range(ng):
        x=(t[train-1]-last[v])/scale[v]
        for b in range(14):
            den[v,b]+=min(x,edges[b+1])-edges[b]
            if x<edges[b+1]:break
    rates=np.clip(num/den,1e-6,50.)
    for i in range(train,lo):
        for v in persons[pos[i]:pos[i+1]]:
            if v>=0:last[v]=t[i]
    hz=np.empty(ng); out=np.empty(hi-lo); i=lo; nt=0; ne=0
    needed=np.zeros(len(offset)-1,np.bool_)
    lp=np.empty(len(weight));la=np.empty(len(weight))
    zp=np.empty(len(needed));za=np.empty(len(needed))
    while i<hi:
        j=i;nev=0
        while j<hi and t[j]==t[i]:
            if target[j]>=0:
                nev+=1;needed[orders[target[j]]]=True
            j+=1
        if nev>0:
            for v in range(ng):
                x=max(t[i]-last[v],1e-9)/scale[v]
                b=0
                while x>=edges[b+1]:b+=1
                hz[v]=rates[v,b]
            for k in range(len(needed)):
                if not needed[k]:continue
                start=offset[k];stop=offset[k+1];pmax=-np.inf;amax=-np.inf
                for g in range(start,stop):
                    sm=0.;prod=1.;logp=0.
                    for ix in range(ptr[g],ptr[g+1]):
                        val=hz[flat[ix]]
                        sm+=val
                        if k<45:prod*=val
                        else:logp+=np.log(val)
                    lp[g]=weight[g]+(np.log(prod) if k<45 else logp)
                    la[g]=weight[g]+k*np.log(sm/k)
                    pmax=max(lp[g],pmax);amax=max(la[g],amax)
                sp=0.;sa=0.
                for g in range(start,stop):
                    sp+=np.exp(lp[g]-pmax);sa+=np.exp(la[g]-amax)
                zp[k]=np.log(sp)+pmax;za[k]=np.log(sa)+amax
                needed[k]=False
            raw=0.
            for ix in range(i,j):
                g=target[ix]
                if g>=0:
                    k=orders[g]
                    raw+=lp[g]-zp[k]-la[g]+za[k]
            out[nt]=raw/nev; nt+=1;ne+=nev
        for ix in range(pos[i],pos[j]):
            v=persons[ix]
            if v>=0:last[v]=t[i]
        i=j
    return out[:nt],ne

def general(data,prep,r):
    t,key,groups,nodes,pos,_=data
    a,b,c=r['train'],r['start'],r['end']
    check,ids=fold(data,prep,a,b,c,r['cap'])
    assert all(r[k]==v for k,v in check.items())
    ids=np.array(sorted(ids,key=lambda i:len(groups[i])))
    orders=np.array([len(groups[i]) for i in ids])
    ptr=np.r_[0,np.cumsum(orders)]
    offset=np.r_[0,np.cumsum(np.bincount(orders))]
    active,flat=np.unique([v for i in ids for v in groups[i]],return_inverse=True)
    persons=pd.Index(active).get_indexer(nodes)
    weights=np.log(np.bincount(key[:a],minlength=len(groups))[ids]+.5)
    mapping=np.full(len(groups),-1,dtype=np.int64);mapping[ids]=np.arange(len(ids))
    diff,n=higher(t,persons,len(active),a,b,c,flat,ptr,weights,mapping[key],offset,orders,pos)
    assert len(diff)==r['timestamps'] and n==r['eligible'] and np.isfinite(diff).all()
    return diff

def validate_higher():
    rng=np.random.default_rng(154)
    groups=sorted(set(tuple(sorted(rng.choice(15,n,replace=False))) for n in (2,3,4) for _ in range(50)))
    keys=rng.integers(0,len(groups),1800)
    events=[groups[k] for k in keys]
    t=np.repeat(np.arange(600,dtype=float),3)
    data=t,keys,groups,np.array([v for g in events for v in g]),np.r_[0,np.cumsum(list(map(len,events)))],len(t)
    r=scan(data)[0]
    diff=general(data,prepare(data),r)
    legacy=ref.score_dataset_group_propensity(dict(dataset_id='test',status='loaded',times=t,groups=events),5000)
    assert abs(legacy['degk_tb_mean']-diff.mean())<1e-10
    assert legacy['events_scored']==r['eligible'] and legacy['timestamps_scored']==len(diff)
    print('higher-order parity',len(diff),diff.mean())

def evaluate(data,prep,r):
    t,key,groups,nodes,pos,_=data
    if pos is not None and not np.all(np.diff(pos)==2):return general(data,prep,r)
    if pos is not None:groups=np.asarray(groups)
    a,b,c=r['train'],r['start'],r['end']
    check,ids=fold(data,prep,a,b,c,r['cap'])
    assert all(r[k]==v for k,v in check.items())
    active,pair=np.unique(groups[ids].ravel(),return_inverse=True)
    persons=pd.Index(active).get_indexer(nodes).reshape(-1,2)
    weights=np.bincount(key[:a],minlength=len(groups))[ids]+.5
    mapping=np.full(len(groups),-1,dtype=np.int64);mapping[ids]=np.arange(len(ids))
    diff,n=compute(t,persons,len(active),a,b,c,pair.reshape(-1,2),weights,mapping[key])
    assert len(diff)==r['timestamps'] and n==r['eligible'] and np.isfinite(diff).all()
    return diff

def classify(lo,hi):
    return 'multiplicative' if lo>1e-12 else 'additive' if hi< -1e-12 else 'inconclusive'

def qualify(rows):
    n=sum(r['eligible'] for r in rows); ts=sum(r['timestamps'] for r in rows)
    cov=n/max(1,sum(r['test'] for r in rows))
    return n>=50 and ts>=20 and cov>=.005

def process(job,w):
    name,path,count,known=job
    if not known and not output_for(w,name).exists():raise ValueError(name)
    file=w/'scores'/(output_for(w,name).stem+'.csv')
    if file.exists():return
    rows=json.loads(output_for(w,name).read_text())
    scores=[];data=None
    for panel in (('rolling',) if known else ('single5','single20','rolling')):
        rr=[r for r in rows if r['panel']==panel]
        if not qualify(rr):continue
        if data is None:
            data=events(path,large=name in STREAM);prep=prepare(data)
        parts=[evaluate(data,prep,r) for r in rr if r['eligible']]
        diffs=np.concatenate(parts)
        rng=np.random.default_rng(20261219+int(hashlib.sha256(name.encode()).hexdigest()[:8],16))
        if len(diffs)<12000:
            low,high=ref._block_bootstrap_ci(diffs,2000,rng)
        else:
            boot=[]
            for i in range(0,2000,8):
                boot.extend(diffs[rng.integers(0,len(diffs),(8,len(diffs)))].mean(axis=1))
            low,high=np.quantile(boot,[.025,.975])
        cl,ch=ref._coarse_contiguous_ci(diffs,20,2000,rng)
        scores.append(dict(dataset_id=name,panel=panel,mean=diffs.mean(),lo=low,hi=high,
            label=classify(low,high),block_lo=cl,block_hi=ch,block_label=classify(cl,ch),
            positive_folds=sum(x.mean()>0 for x in parts),scored_folds=len(parts)))
    if scores:
        pd.DataFrame(scores).to_csv(file,index=False)
        return name

def validate():
    for repeat in (1,3):
        rng=np.random.default_rng(421)
        pairs=np.sort([rng.choice(18,2,replace=False) for _ in range(1800)],axis=1)
        t=np.repeat(np.arange(1800//repeat,dtype=float),repeat)
        groups,key=np.unique(pairs,axis=0,return_inverse=True)
        data=t,key,groups,pairs.ravel(),None,len(t)
        r=scan(data)[0]
        diff=evaluate(data,prepare(data),r)
        legacy=ref.score_dataset_group_propensity(dict(dataset_id='test',status='loaded',times=t,groups=list(map(tuple,pairs))),5000)
        assert abs(legacy['degk_tb_mean']-diff.mean())<1e-10
        assert legacy['events_scored']==r['eligible'] and legacy['timestamps_scored']==len(diff)
        print('reference parity',repeat,len(diff),diff.mean())
if __name__=='__main__':
    validate();validate_higher()
    opt=args()
    w=opt.work
    (w/'scores').mkdir(exist_ok=True)
    d=cohort()
    jobs=sorted(inventory(opt.store,opt.arrays),key=lambda x:x[2])
    with ProcessPoolExecutor(max_workers=opt.workers) as pool:
        tasks=[pool.submit(process,j,w) for j in jobs if (opt.all or not j[-1]) and (not os.getenv('HIGH_ONLY') or d.loc[j[0],'native_representation']=='native_higher_order')]
        for task in as_completed(tasks):
            name=task.result()
            if name:print(name,flush=True)
