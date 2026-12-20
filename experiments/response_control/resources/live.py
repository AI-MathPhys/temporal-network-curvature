"""Real, serial UDP receiver workers with rate-limited service and immutable deadlines."""
import argparse,hashlib,json,os,socket,time,struct,sys
import multiprocessing as mp
from pathlib import Path
import numpy as np
import pandas as pd
from settings import DATA,stream
from traffic import R,N,T,D,design,feedback_plan,phases,planned,fixed,POLICIES
C=4
SPEED=[130,155,180,205,230]
HEADER=struct.Struct('!III')
PAYLOAD=bytes((k*37+19)%256 for k in range(512-HEADER.size))
CHECK=sum(PAYLOAD)*20
def until(mark):
    delta=mark-time.perf_counter()
    if delta>.00055:time.sleep(delta-.00035)
    while time.perf_counter()<mark:pass
def worker(conn):
    s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM);s.bind(('127.0.0.1',0))
    s.settimeout(4);conn.send(s.getsockname())
    while True:
        cfg=conn.recv()
        if cfg is None:break
        run,epoch,speed=cfg
        jobs=[];cpu=time.process_time_ns()
        for _ in range(C*N):
            raw=s.recv(1024)
            base=time.perf_counter()
            tag,msg,units=HEADER.unpack(raw[:HEADER.size])
            assert len(raw)==512 and tag==run and 1<=units<=3
            body=raw[HEADER.size:]
            count=sum(sum(body) for i in range(20*units))
            assert count==CHECK*units
            # One real job at a time. Mandatory service interval includes computation.
            until(base+units/(2*speed))
            end=time.perf_counter()
            jobs.append((msg,base-epoch,end-epoch,units))
            conn.send(units)
        conn.send((jobs,(time.process_time_ns()-cpu)*1e-9))
    s.close()
class Fleet:
    def __init__(self):
        self.ctrl=[];self.proc=[];self.tag=0;self.s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
        for j in range(R):
            a,b=mp.Pipe();p=mp.Process(target=worker,args=(b,),daemon=True);p.start()
            self.ctrl.append(a);self.proc.append(p)
        self.addr=[a.recv() for a in self.ctrl]
    def close(self):
        for c in self.ctrl:c.send(None)
        for p in self.proc:p.join(5)
        self.s.close()
    def trial(self,stage,b,policy,speed,setup):
        nominal,delay,work,plans,pred=setup
        self.tag+=1;origin=time.perf_counter()+.025
        for c in self.ctrl:c.send((self.tag,origin,speed))
        rows=[];pending=[];issue=np.zeros(R);done=np.zeros(R);acks=np.zeros(R,int)
        offsets=np.zeros((C,N));lateness=[]
        # Build each cycle only at its generation time. Pending sends emulate edge delay.
        for cycle in range(C):
            mark=origin+cycle*T
            until(mark)
            if policy=='feedback':
                for j,c in enumerate(self.ctrl):
                    while acks[j]<N*cycle and c.poll():
                        done[j]+=c.recv()/2;acks[j]+=1
                x=phases(feedback_plan(nominal,issue-done,speed,work[cycle]))
            else:x=plans[policy]
            offsets[cycle]=x
            for i in range(N):
                packet=HEADER.pack(self.tag,cycle*N+i,int(work[cycle,i]))+PAYLOAD
                for j in range(R):
                    pending.append((mark+x[i]+delay[cycle,i,j],j,packet))
            pending.sort()
            while pending and (cycle==C-1 or pending[0][0]<mark+T):
                target,j,packet=pending.pop(0)
                until(target);self.s.sendto(packet,self.addr[j]);lateness.append(time.perf_counter()-target)
            issue+=work[cycle].sum()/2
        cpu=0
        for j,c in enumerate(self.ctrl):
            for _ in range(N*C-acks[j]):c.recv()
            jobs,used=c.recv();cpu+=used
            assert sorted(i for i,*rest in jobs)==list(range(N*C))
            for msg,begin,end,units in jobs:
                cyc,i=divmod(msg,N)
                assert units==work[cyc,i]
                rows.append((j,msg,cyc*T,offsets[cyc,i],delay[cyc,i,j],begin,end,units))
        lat=np.array([r[6]-r[2] for r in rows])
        err=float(np.quantile(lateness,.95))*1000
        return dict(stage=stage,block=b,trial=self.tag,policy=policy,speed=speed,predicted=pred.get(policy,np.nan),
                offered=len(rows),units=sum(r[-1] for r in rows)/2,delivery=(lat<=D).mean(),
                p95_ms=np.quantile(lat,.95)*1000,cpu_s=cpu,throughput=len(rows)/max(r[6] for r in rows),
                send_p95_ms=err,qc=err<=2.0),rows
def source_hash():
    return hashlib.sha256(b''.join((Path(__file__).parent/n).read_bytes().replace(b'\r\n',b'\n')
                           for n in ['live.py','traffic.py','service.py'])).hexdigest()
def run(stage):
    lock=DATA/'live_lock.json';filename=DATA/f'live_{stage}.csv'
    assert not filename.exists(),'use a fresh output directory for replication'
    if stage=='pilot':n=4
    else:
        config=json.loads(lock.read_text());assert config['hash']==source_hash();n=config['blocks']
    rows=[];packets=[];fleet=Fleet()
    try:
        for b in range(n):
            nominal,delay,work=design(stage,b,C)
            plans=fixed(nominal,work,C)
            pred={k:planned(x,nominal,work) for k,x in plans.items()}
            setup=nominal,delay,work,plans,pred
            trials=[(a,s) for a in POLICIES for s in SPEED]
            for j in stream('order',stage,b).permutation(len(trials)):
                p,s=trials[j]
                item,trace=fleet.trial(stage,b,p,s,setup)
                rows.append(item);packets.extend([(item['trial'],*r) for r in trace])
            print(stage,b+1,n,flush=True)
    finally:fleet.close()
    df=pd.DataFrame(rows)
    df.to_csv(filename,index=False)
    pd.DataFrame(packets,columns='trial receiver message release phase injected begin end units'.split()).to_parquet(DATA/f'jobs_{stage}.parquet',index=False)
    if stage=='pilot':
        print(df.groupby(['policy','speed']).delivery.mean().unstack().round(3))
        print(df.groupby('block').qc.all(),df.send_p95_ms.describe())
        print(source_hash())
if __name__=='__main__':run(sys.argv[1])
