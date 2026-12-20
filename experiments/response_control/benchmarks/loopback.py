"""Local UDP experiment. Four separate receiver processes, 20 logical publishers.
One-way traffic with no retry or flow control. No service outside loopback.
"""
from common_rc import *
from robust_mixture import solve
from rank_regret import regret
from time import perf_counter_ns,sleep
import multiprocessing as mp,socket,struct,math,itertools,argparse
MS=1000000
T=6*MS
PERIOD=12
N=20
NREC=4
CYCLES=3
CAPS=[1,2,3,4]
RECIPE=[[9]+[1]*11,[2]*10,[3]*6+[2],[5]+[2]*6+[1]*3,[4]*5,[1]*8+[3]*4,
        [6]+[2]*4+[1]*6,[2,1,2,2,1,2,2,1,2,2,1,2]]
DELAY=stream('route').uniform(.05,1.8,(N,NREC))
def patterns():
    base=[]
    for j,c in enumerate(RECIPE):
        assert sum(c)==N and len(c)<=PERIOD
        slots=np.floor(np.arange(len(c))*PERIOD/len(c)).astype(int)
        x=np.repeat(slots,c)+.5
        base.append(stream('phases',j).permutation(x))
    base.append((np.arange(N)+.5)*PERIOD/N)
    base.append((np.arange(N)*PERIOD/N-DELAY.mean(1)+.5)%PERIOD)
    return np.array(base)
def flight(stage,block,periods):
    g=stream('route',stage,block)
    unseen=stage!='pilot'
    offsets=g.normal(0,.22 if unseen else .08,(N,NREC))
    if unseen:offsets+=g.normal(0,.14,(1,NREC))
    return np.clip(DELAY+offsets+g.normal(0,.13 if unseen else .05,(periods,N,NREC)),.01,2.8)
def events(phases,latencies):
    return (np.asarray(phases)[:,:,None]+latencies+np.arange(len(phases))[:,None,None]*PERIOD+.25)
def receive(link):
    s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM);s.bind(('127.0.0.1',0))
    s.settimeout(3.);link.send(s.getsockname())
    try:
        while True:
            tag=link.recv()
            if tag is None:break
            rows=[]
            while True:
                m=s.recv(1024);now=perf_counter_ns()
                if len(m)==1:break
                trial,j=struct.unpack('!II',m[:8])
                if trial==tag:rows.append((j,now))
            link.send(rows)
    finally:s.close()
class Harness:
    def __init__(self):
        self.s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
        self.links=[];self.address=[];self.children=[];self.tag=0
        for j in range(NREC):
            a,b=mp.Pipe();p=mp.Process(target=receive,args=(b,),daemon=True);p.start()
            self.children.append(p);self.links.append(a)
        self.address=[a.recv() for a in self.links]
    def close(self):
        for a in self.links:a.send(None)
        for p in self.children:p.join(5)
        self.s.close()
    def trial(self,phases,delays,persist):
        self.tag+=1
        target=events(phases,delays).reshape(-1,NREC)
        for a in self.links:a.send(self.tag)
        schedule=sorted((int(target[k,j]*T),self.address[j],struct.pack('!II',self.tag,k)+bytes(504))
                        for k,j in np.ndindex(target.shape))
        origin=perf_counter_ns()+10*MS
        for dt,addr,packet in schedule:
            rem=origin+dt-perf_counter_ns()
            if rem>1.2*MS:sleep((rem-.6*MS)/1e9)
            while perf_counter_ns()<origin+dt:pass
            self.s.sendto(packet,addr)
        for addr in self.address:self.s.sendto(b'.',addr)
        arrivals=[a.recv() for a in self.links];lat=[];samples=[]
        total=target.size
        for j,rows in enumerate(arrivals):
            assert len(set(k for k,t in rows))==len(rows)
            times=np.array([(t-origin)/T for k,t in rows])
            lat.extend([abs((t-origin)/T-target[k,j]) for k,t in rows])
            samples.append(times)
        quantile=float(np.quantile(lat,.95)) if lat else 1e6
        metrics=dict(received=len(lat),offered=total,p95_slots=quantile,qc=len(lat)==total and quantile<=.40)
        for cap in CAPS:
            good=0;timely=0;tail=[]
            for j,times in enumerate(samples):
                occ={};free=0.
                for (k,_),t in zip(arrivals[j],times):
                    slot=int(t)
                    if not persist:
                        if occ.get(slot,0)>=cap:continue
                        occ[slot]=occ.get(slot,0)+1;finish=t
                    else:
                        if (free-t)*cap>=3:continue
                        finish=max(t,free)+1/cap;free=finish
                    good+=1;elapsed=finish-(target[k,j]-delays.reshape(-1,NREC)[k,j])
                    tail.append(elapsed*T/MS)
                    timely+=elapsed<=3
            metrics.update({f'y{cap}':good/total,f'd{cap}':timely/total,f'tail{cap}':np.quantile(tail,.95)})
        return metrics
def pilot(h):
    rows=[];P=patterns()
    for b in range(8):
        delays=flight('pilot',b,CYCLES)
        for j in stream('pilot',b).permutation(len(P)):
            rows.append(dict(block=b,policy=int(j),**h.trial([P[j]]*CYCLES,delays,False)))
        print('pilot',b,flush=True)
    x=save(rows,'loopback_pilot.csv')
    ok=x.groupby('block').qc.all()
    if ok.sum()<5:raise ValueError('insufficient pilot quality')
    a=x[x.block.isin(ok[ok].index)].pivot(index='block',columns='policy',values=['y1','y3'])
    ys=a.values.reshape(len(a),2,-1).transpose(0,2,1);Y=ys.mean(0)
    w,reg,dual=solve(Y);chosen=dict(A=int(Y[:,0].argmax()),B=int(Y[:,1].argmax()),
                                  R=int(regret(Y).max(1).argmin()),D=len(P)-1)
    sd=float(max((ys[:,j,:]-w@ys).std(0,ddof=1).max() for j in chosen.values()))
    count=max(24,min(64,math.ceil(((2.5+.84)*sd/.02)**2)))
    content=dict(seed='RC120',sha256=hashlib.sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest(),
                 calibration=['K1','K3'],holdout=CAPS,policies=chosen,mixture=w.tolist(),sd=sd,blocks=count,
                 required=math.ceil(.85*count),pilot_regret=reg,menu=Y.tolist())
    dump(content,'loopback_lock.json')
    print(content)
def confirm(h):
    lock=json.loads((OUT/'loopback_lock.json').read_text())
    assert hashlib.sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest()==lock['sha256']
    assert not (OUT/'prospective_validation.csv').exists(),'use an empty study output directory for a replication'
    P=patterns();w=np.array(lock['mixture']);frozen=lock['policies']
    rows=[];n=lock['blocks']
    for b in range(n):
        for label,cycles in [('reset',CYCLES),('persistent',2*CYCLES)]:
            delays=flight(label,b,cycles)
            rng=stream(label,b,'order')
            choices={str(j):[P[j]]*cycles for j in range(len(P)) if label=='reset' or j in set(frozen.values()) or w[j]>1e-10}
            if label=='persistent':choices['switch']=P[rng.choice(len(P),size=cycles,p=w)]
            for j in rng.permutation(list(choices)):
                rows.append(dict(block=b,mode=label,policy=j,**h.trial(choices[j],delays,label=='persistent')))
        print('block',b+1,n,flush=True)
    save(rows,'prospective_validation.csv')
if __name__=='__main__':
    mp.freeze_support()
    parser=argparse.ArgumentParser();parser.add_argument('mode',choices=['pilot','confirm'])
    args=parser.parse_args()
    h=Harness()
    try:(pilot if args.mode=='pilot' else confirm)(h)
    finally:h.close()
