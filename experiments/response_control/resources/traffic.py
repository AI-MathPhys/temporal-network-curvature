"""Common prospective workload. Seconds, immutable releases, three receiving sites."""
import numpy as np
from settings import stream
from service import spectrum,required
N=12
R=3
T=.080
D=.100
POLICIES=['pacing','delay','feedback','guided']
def design(stage,b,C):
    g=stream('workload',stage,b)
    nominal=g.uniform(.003,.035,(N,R))
    sigma={'pilot':.001,'holdout':.003,'model':.004}[stage]
    actual=np.clip(nominal+g.normal(0,sigma,(C,N,R)),.0005,.055)
    # A common path disturbance. This delay is unavailable to the optimizer.
    actual+=g.binomial(1,.17,(C,1,R))*g.uniform(0,.014,(C,1,R))
    counts=[2]*N if stage=='pilot' else [1]*4+[2]*4+[3]*4
    units=np.array([g.permutation(counts) for j in range(C)])
    return nominal,actual,units
def delay_plan(nominal):
    return np.argsort(-nominal.max(1),kind='stable')
def feedback_plan(nominal,outstanding,speed,units):
    # Use remaining service per receiver to fill likely idle gaps first.
    free=np.asarray(outstanding,dtype=float)/speed
    available=set(range(N));order=[]
    for j in range(N):
        ready=j*.0025+nominal
        score=(np.maximum(0,ready-free)).sum(1)-.20*nominal.max(1)
        k=min(available,key=lambda i:(score[i],i))
        available.remove(k);order.append(k)
        free=np.maximum(free,ready[k])+units[k]/(2*speed)
    return np.asarray(order)
def phases(order,gap=.0025):
    x=np.empty(N);x[order]=np.arange(N)*gap;return x
def fixed(nominal,units,C):
    delay=phases(delay_plan(nominal))
    pace=phases(np.arange(N),T/N)
    g=stream('library')
    menus=[pace,delay,phases(nominal.mean(1).argsort()),phases(nominal.max(1).argsort())]
    for i in range(92):
        menus.append(phases(g.permutation(N)))
    def score(x):
        arr=np.arange(C)[:,None,None]*T+x[None,:,None]+nominal[None,:,:]
        rates=critical(arr,units)
        return tuple(required(rates,[.90,.95,.99]))
    best=min(menus,key=score)
    return {'pacing':pace,'delay':delay,'guided':best}
def critical(arr,units):
    C=arr.shape[0]
    d=np.repeat(np.arange(C)*T+D,N);ans=[]
    for j in range(R):
        t=arr[:,:,j].ravel();order=t.argsort(kind='stable')
        ans.append(spectrum(t[order],units.ravel()[order]/2,d[order]))
    return np.concatenate(ans)
def planned(x,nominal,units):
    C=len(units);rate=critical(np.arange(C)[:,None,None]*T+x[None,:,None]+nominal,units)
    return float(required(rate,[.90])[0])
