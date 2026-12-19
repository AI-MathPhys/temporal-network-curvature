"""Strict SI recurrences on compact windows. Never project across equal times."""
import numpy as np
from numba import njit


@njit(cache=True)
def compact(flat, n):
    rank=np.full(n,-1,np.int64)
    local=np.empty_like(flat)
    size=0
    for k in range(len(flat)):
        u=flat[k]
        if rank[u]<0:
            rank[u]=size
            size+=1
        local[k]=rank[u]
    return local,rank,size


@njit(cache=True)
def dense_dmp(t,ptr,f,n,end,source,p,limit):
    # Keep old reverse messages for every sender for which division can
    # affect a binary64 result. With survival <=1e-30 even division by
    # 1e-12 rounds the resulting cavity activation to exactly one.
    surv=np.ones(n)
    surv[source]=0.
    msg=np.zeros((n,n))
    before=np.ones(n)
    # Sender snapshots are filled only for nodes present in this batch.
    ops=0
    i=0
    scratch=np.empty(1024)
    while i<len(t) and t[i]<=end:
        h=i+1
        while h<len(t) and t[h]==t[i]:
            h+=1
        nb=0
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
                if sj<=1e-30:
                    continue
                if nb+b-a>len(scratch):
                    new=np.empty(max(2*len(scratch),nb+b-a))
                    new[:nb]=scratch[:nb]
                    scratch=new
                for r in range(a,b):
                    denom=1.-msg[f[r],j]
                    scratch[nb]=1.-min(1.,sj/denom) if denom>1e-12 else 1.-sj
                    nb+=1
        nb=0
        for e in range(i,h):
            a,b=ptr[e],ptr[e+1]
            if b-a<2:
                continue
            for k in range(a,b):
                j=f[k]
                sj=before[j]
                if sj>=1.-1e-15:
                    continue
                for r in range(a,b):
                    l=f[r]
                    cav=1.
                    if sj>1e-30:
                        cav=scratch[nb]
                        nb+=1
                    if l==j or l==source or cav<=1e-15 or surv[l]==0.:
                        # Zero is absorbing. Future reverse reads by l always
                        # have cavity one, including when its denominator clips.
                        continue
                    old=msg[j,l]
                    new_t=min(.999999999999,(1.-p)*old+p*cav)
                    msg[j,l]=new_t
                    surv[l]*=(1.-new_t)/max(1.-old,1e-12)
        i=h
    reach=1.
    for v in range(n):
        if v!=source:
            reach+=1.-min(1.,max(0.,surv[v]))
    return reach


@njit(cache=True)
def dense_exact(t,ptr,f,n,end,source,p,limit):
    # Only direct neighbours of the source can relay a two-hop path.
    direct=np.full(n,-1,np.int64)
    count=0
    for e in range(len(t)):
        if t[e]>end:
            break
        a,b=ptr[e],ptr[e+1]
        for k in range(a,b):
            if f[k]==source:
                for r in range(a,b):
                    if direct[f[r]]<0 and f[r]!=source:
                        direct[f[r]]=count
                        count+=1
                break
    msg=np.zeros((count,n))
    first=np.zeros(n)
    prod=np.ones(n)
    mass=np.zeros(n)
    upper=np.zeros(n)
    upper[source]=1.
    remainder=np.zeros(n)
    q1=np.empty(n)
    q2=np.empty(n)
    qa=np.empty(n)
    qf=np.empty(n)
    m1=g2=g3=0.
    ops=0
    i=0
    while i<len(t) and t[i]<=end:
        h=i+1
        while h<len(t) and t[h]==t[i]:
            h+=1
        for k in range(ptr[i],ptr[h]):
            j=f[k]
            q1[j]=first[j]
            q2[j]=mass[j]
            qa[j]=upper[j]
            qf[j]=min(1.,1.-prod[j]+remainder[j])
        for e in range(i,h):
            a,b=ptr[e],ptr[e+1]
            if b-a<2:
                continue
            for k in range(a,b):
                j=f[k]
                if qa[j]<=1e-15:
                    continue
                ops+=b-a
                if ops>limit:
                    return np.nan,np.nan,np.nan,np.nan,np.nan,np.nan,np.nan,np.nan,np.nan
                for r in range(a,b):
                    l=f[r]
                    if l==source or l==j:
                        continue
                    upper[l]+=p*min(qa[j],1.-upper[l])
                    if j==source:
                        m1+=p
                        first[l]=1.-(1.-first[l])*(1.-p)
                        continue
                    if qf[j]>1e-15:
                        remainder[l]+=p*min(qf[j],1.-remainder[l])
                    if q2[j]>1e-15:
                        g3+=q2[j]*p
                    if q1[j]>1e-15:
                        g2+=q1[j]*p
                        old=msg[direct[j],l]
                        new=min(.999999999999,(1.-p)*old+p*q1[j])
                        msg[direct[j],l]=new
                        mass[l]+=new-old
                        if 1.-old>1e-12:
                            prod[l]*=(1.-new)/(1.-old)
        i=h
    prod[:]=1.
    for r in range(count):
        for l in range(n):
            prod[l]*=1.-msg[r,l]
    g1=gex=0.
    n2=tight=ubf=uba=1.
    for l in range(n):
        if l==source:
            continue
        g1+=first[l]
        extra=(1.-first[l])*(1.-prod[l])
        gex+=extra
        low=first[l]+extra
        hi=min(1.,low+remainder[l])
        n2+=low
        tight+=max(low,min(hi,upper[l]))
        ubf+=hi
        uba+=upper[l]
    return m1,g1,g2,gex,g3,n2,tight,ubf,uba
