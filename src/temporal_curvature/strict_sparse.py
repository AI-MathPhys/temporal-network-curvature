"""Index repeated unordered contacts once per window, then apply strict DMP."""
import numpy as np
from numba import njit


@njit(cache=True)
def pair_slots(ptr,f,n):
    # Adjacency of incidence positions, including repeated participants.
    offsets=np.zeros(n+1,np.int64)
    for u in f:
        offsets[u+1]+=1
    offsets=np.cumsum(offsets)
    cursor=offsets.copy()
    event=np.empty(len(f),np.int32)
    pos=np.empty(len(f),np.int32)
    start=np.zeros(len(ptr),np.int64)
    for e in range(len(ptr)-1):
        size=ptr[e+1]-ptr[e]
        start[e+1]=start[e]+size*size
        for k in range(ptr[e],ptr[e+1]):
            u=f[k]
            event[cursor[u]]=e
            pos[cursor[u]]=k
            cursor[u]+=1
    if start[-1]>=2147483647:
        raise MemoryError("window needs a larger slot index")
    slots=np.zeros(start[-1],np.int32)
    seen=np.full(n,-1,np.int32)
    prev=np.empty(n,np.int64)
    rev=np.empty(n,np.int64)
    count=0
    for j in range(n):
        # A repeated target within an event can repeat a pair.
        for q in range(offsets[j],offsets[j+1]):
            e=event[q]
            a,b=ptr[e],ptr[e+1]
            size=b-a
            x=pos[q]-a
            base=start[e]+x*size
            for y in range(size):
                l=f[a+y]
                if l<=j:
                    continue
                if seen[l]!=j:
                    seen[l]=j
                    prev[l]=base+y
                    rev[l]=start[e]+y*size+x
                else:
                    addr=slots[prev[l]]
                    if addr==0:
                        count+=1
                        addr=count
                        slots[prev[l]]=addr
                        slots[rev[l]]=-addr
                    slots[base+y]=addr
                    slots[start[e]+y*size+x]=-addr
    return start,slots,count


@njit(cache=True)
def sparse_dmp(t,ptr,f,n,end,source,p,limit,start,slots,count):
    # Zero slot means there is just one such contact in this window.
    # Both directions start at zero and neither message will be read again.
    # A signed slot encodes both directions of a repeated contact.
    surv=np.ones(n)
    surv[source]=0.
    before=np.empty(n)
    msg=np.zeros(2*count+2)
    prior=np.empty_like(msg)
    stamp=np.full(len(msg),-1,np.int32)
    ops=0
    i=0
    while i<len(t) and t[i]<=end:
        h=i+1
        while h<len(t) and t[h]==t[i]:
            h+=1
        for k in range(ptr[i],ptr[h]):
            j=f[k]
            before[j]=surv[j]
        for e in range(i,h):
            a,b=ptr[e],ptr[e+1]
            if b-a<2:
                continue
            for k in range(a,b):
                j=f[k]
                sj=before[j]
                if sj>=1.-1e-15:
                    continue
                ops+=b-a
                if ops>limit:
                    return np.nan
                base=start[e]+(k-a)*(b-a)
                for r in range(a,b):
                    l=f[r]
                    if l==j or surv[l]==0.:
                        continue
                    addr=slots[base+r-a]
                    if addr==0:
                        surv[l]*=1.-min(.999999999999,p*(1.-sj))
                        continue
                    idx=2*abs(addr)+int(addr<0)
                    rev=idx^1
                    denom=1.-(prior[rev] if stamp[rev]==i else msg[rev])
                    cav=1.-min(1.,sj/denom) if denom>1e-12 else 1.-sj
                    if cav<=1e-15:
                        continue
                    old=msg[idx]
                    if stamp[idx]!=i:
                        prior[idx]=old
                        stamp[idx]=i
                    new=min(.999999999999,(1.-p)*old+p*cav)
                    msg[idx]=new
                    surv[l]*=(1.-new)/max(1.-old,1e-12)
        i=h
    reach=1.
    for v in range(n):
        if v!=source:
            reach+=1.-min(1.,max(0.,surv[v]))
    return reach
