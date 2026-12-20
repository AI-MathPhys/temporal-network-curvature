"""Exact critical rates and independent completion-time checks. Work per second."""
from numba import njit
import numpy as np
@njit(cache=True)
def spectrum(t,w,d):
    """Success iff speed >= returned rate. t in seconds, stable FIFO, aligned deadlines.
    Points (t_i, work completed before i) on a lower hull. The ray to
    (deadline_j, cumulative work through j) with largest slope is tangent.
    """
    n=len(t);x=np.empty(n);y=np.empty(n);size=0;total=0.
    out=np.empty(n)
    for j in range(n):
        assert w[j]>0 and (j==0 or t[j]>=t[j-1])
        if not size or t[j]>x[size-1]:
            while size>=2:
                a=size-2;b=size-1
                if (y[b]-y[a])*(t[j]-x[b])<(total-y[b])*(x[b]-x[a]):break
                size-=1
            x[size]=t[j];y[size]=total;size+=1
        total+=w[j]
        if t[j]>=d[j]:
            out[j]=np.inf;continue
        l=0;r=size-1
        while l<r:
            i=(l+r)//2
            if (total-y[i])*(d[j]-x[i+1]) >= (total-y[i+1])*(d[j]-x[i]):r=i
            else:l=i+1
        out[j]=(total-y[l])/(d[j]-x[l])
    return out
@njit(cache=True)
def complete(t,w,speed):
    last=-np.inf;out=np.empty(len(t))
    for j in range(len(t)):
        last=max(t[j],last)+w[j]/speed;out[j]=last
    return out
def required(rates,targets):
    a=np.sort(rates)
    return a[np.ceil(np.asarray(targets)*len(a)).astype(int)-1]
def slow(t,w,d):
    v=np.r_[0.,np.cumsum(w)]
    return np.array([max((v[j+1]-v[:j+1])/(deadline-t[:j+1])) if deadline>t[j] else np.inf for j,deadline in enumerate(d)])
