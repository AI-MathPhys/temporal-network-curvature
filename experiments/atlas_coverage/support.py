"""Matched support screening. No likelihoods are used in deciding qualification."""
from pathlib import Path
import argparse, io, json, zipfile, hashlib, tempfile, traceback, os
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
import pandas as pd
import pyarrow as ar

ROOT=Path(__file__).resolve().parents[2]
D=ROOT/'data'
S=ROOT/'supplementary_data_1'
A=D/'atlas_expansion'
ID='dataset_id'
F='family_id'
def cohort():
    z=pd.read_csv(S/'characterized_networks.csv',low_memory=False)
    z[ID]=z.record_id.mask(z.record_id.eq('sociopatterns:high-school-dynamic-contact-networks'),z.network_id)
    assert len(z)==387 and z[ID].is_unique
    return z.set_index(ID)

def inventory(store,arrays):
    df=cohort()
    elig=pd.read_csv(D/'atlas381_eligibility.csv',low_memory=False).set_index(ID)
    extra=pd.read_csv(A/'propensity_selected.csv').query("is_reference_view").set_index(ID)
    tasks=[]
    for key,row in df.iterrows():
        if key in extra.index:
            path=arrays/(extra.loc[key,'stream']+'.npz')
        else:
            rel=Path(elig.loc[key,'local_npz_relpath'])
            path=next((p for p in [store/rel,store/rel.name,store/(rel.name+'.zst')] if p.exists()),store/rel)
        tasks.append((key,path,int(row.verified_events),bool(row.primary_propensity)))
    return tasks

def member(z,name,limit):
    with z.open(name+'.npy') as f:
        version=np.lib.format.read_magic(f)
        read=np.lib.format.read_array_header_1_0 if version==(1,0) else np.lib.format.read_array_header_2_0
        shape,_,dtype=read(f)
        assert len(shape)==1 and dtype.kind in 'iuf'
        size=min(shape[0],limit)*dtype.itemsize
        raw=f.read(size)
        assert len(raw)==size
        return np.frombuffer(raw,dtype=dtype),shape[0]

def unordered_prefix(z,limit):
    """Recover chronological prefix for an unordered dyadic archive, bounding scratch RAM."""
    t,total=member(z,'time',2**63)
    if not np.isfinite(t).all():raise ValueError('nonfinite time')
    threshold=np.partition(t,limit)[limit]
    sel=np.flatnonzero(t<threshold)
    times=t[sel].astype(float)
    del t
    def gather(name):
        with z.open(name+'.npy') as f:
            version=np.lib.format.read_magic(f)
            shape,_,dtype=(np.lib.format.read_array_header_1_0 if version==(1,0) else np.lib.format.read_array_header_2_0)(f)
            assert shape[0]==total and dtype.kind in 'iuf'
            out=np.empty(len(sel),dtype=dtype)
            for start in range(0,total,4_000_000):
                n=min(total-start,4_000_000)
                values=np.frombuffer(f.read(n*dtype.itemsize),dtype)
                lo,hi=np.searchsorted(sel,[start,start+n])
                out[lo:hi]=values[sel[lo:hi]-start]
            return out
    if member(z,'src',1)[1]:return times,gather('src'),gather('dst')
    ptr,_=member(z,'event_ptr',total+1)
    sizes=ptr[sel+1]-ptr[sel]
    assert np.isin(sizes,[1,2]).all()
    sel,times=sel[sizes==2],times[sizes==2]
    sel=(ptr[sel,None]+np.arange(2)).ravel()
    total=ptr[-1]
    flat=gather('event_nodes').reshape(-1,2)
    return times,flat[:,0],flat[:,1]

def streaming_prefix(path,limit):
    """Stored ZIP64 dyad members. Determine the true prefix in bounded memory."""
    import struct
    with ar.input_stream(str(path),compression='zstd') as s:
        gathered={}
        while len(gathered)<3:
            k=struct.unpack('<4s5H3I2H',s.read(30))
            assert k[0]==b'PK\x03\x04' and k[2:4]==(0,0)
            name=s.read(k[-2]).decode(); extra=s.read(k[-1])
            size=struct.unpack('<HHQQ',extra)[-1] if k[7]==4294967295 else k[7]
            if name not in ('time.npy','src.npy','dst.npy'):
                while size:
                    chunk=s.read(min(size,8*1024**2))
                    assert chunk
                    size-=len(chunk)
                continue
            version=np.lib.format.read_magic(s)
            header_size=2 if version==(1,0) else 4
            length=s.read(header_size)
            h=io.BytesIO(length+s.read(int.from_bytes(length,'little')))
            shape,_,dtype=(np.lib.format.read_array_header_1_0 if version==(1,0) else np.lib.format.read_array_header_2_0)(h)
            assert len(shape)==1 and dtype.kind in 'iuf' and size==8+h.tell()+dtype.itemsize*shape[0]
            if name=='time.npy':
                total=shape[0]
                top=np.empty(0,dtype=dtype);sel=np.empty(0,dtype=int)
            else:
                assert shape[0]==total
                out=np.empty(len(sel),dtype=dtype)
            for start in range(0,total,4_000_000):
                n=min(total-start,4_000_000)
                vals=np.frombuffer(s.read(n*dtype.itemsize),dtype)
                assert len(vals)==n
                if name=='time.npy':
                    assert np.isfinite(vals).all()
                    if len(top)>limit:
                        use=np.flatnonzero(vals<top[-1])
                        if not len(use):continue
                    else:use=np.arange(n)
                    full=np.concatenate([top,vals[use]]); idx=np.concatenate([sel,use+start])
                    if len(full)>limit:
                        keep=np.argpartition(full,limit)[:limit+1]
                        top,sel=full[keep],idx[keep]
                    else:top,sel=full,idx
                else:
                    a,b=np.searchsorted(sel,[start,start+n])
                    out[a:b]=vals[sel[a:b]-start]
            if name=='time.npy':
                ix=np.flatnonzero(top<top[-1]) if total>limit else np.arange(total)
                ix=ix[np.argsort(sel[ix])]
                sel=sel[ix]
                gathered[name]=top[ix]
            else:gathered[name]=out
    buf=io.BytesIO()
    np.savez(buf,**{k[:-4]:v for k,v in gathered.items()})
    buf.seek(0)
    return buf,total

def events(path,limit=1_000_000,large=False):
    actual=None
    if large and path.suffix=='.zst':
        buf,actual=streaming_prefix(path,limit)
    elif path.suffix=='.zst':
        buf=tempfile.SpooledTemporaryFile(max_size=256*1024**2)
        with ar.input_stream(str(path),compression='zstd') as stream:
            while chunk:=stream.read(8*1024**2):
                if buf.tell()+len(chunk)>5*1024**3:raise ValueError('use streaming prefix')
                buf.write(chunk)
        buf.seek(0)
    else:
        buf=path.open('rb')
    with buf,zipfile.ZipFile(buf) as z:
        t,total=member(z,'time',limit+1)
        t=t.astype(float)
        assert np.isfinite(t).all()
        unordered=total>limit and (np.any(np.diff(t)<0) or path.name.startswith('rescan-global-fishing-watch-events'))
        if unordered:
            t,src,dst=unordered_prefix(z,limit)
        else:
            if total>limit:t=t[:np.searchsorted(t,t[limit])]
            src,_=member(z,'src',len(t)) if 'src.npy' in z.namelist() else (np.empty(0),0)
        n=len(t)
        if len(src):
            if not unordered:dst,_=member(z,'dst',n)
            ok=(src!=dst)&(src>=0)&(dst>=0)
            pair=np.column_stack([np.minimum(src[ok],dst[ok]), np.maximum(src[ok],dst[ok])]).astype(np.int64)
            t=t[ok]
            keys=pd.factorize(pair.view('V16').ravel(),sort=False)[0]
            first=np.unique(keys,return_index=True)[1]
            groups=pair[first]
            nodes=pair.ravel()
            pos=None
        elif n:
            pos,_=member(z,'event_ptr',n+1)
            flat,_=member(z,'event_nodes',int(pos[-1]))
            lookup={}; codes=[]; keep=[]; nodes=[]; lens=[]
            for i,(a,b) in enumerate(zip(pos[:-1],pos[1:])):
                group=tuple(sorted(set(flat[a:b].tolist())))
                if len(group)<2:continue
                keep.append(i); codes.append(lookup.setdefault(group,len(lookup)))
                nodes.extend(group); lens.append(len(group))
            keys=np.array(codes,dtype=int)
            groups=list(lookup)
            t=t[keep]
            pos=np.r_[0,np.cumsum(lens,dtype=int)]
            nodes=np.asarray(nodes,dtype=np.int64)
        else:return np.empty(0),np.empty(0,dtype=int),[],np.empty(0,dtype=int),None,total
    if np.any(np.diff(t)<0):
        order=np.argsort(t,kind='stable')
        t=t[order];keys=keys[order]
        if pos is None:nodes=nodes.reshape(-1,2)[order].ravel()
        else:
            nodes=np.fromiter((v for i in keys for v in groups[i]),dtype=np.int64)
            pos=np.r_[0,np.cumsum(np.diff(pos)[order])]
    return t,keys,groups,nodes,pos,actual or total

def boundaries(t):
    return [int(np.searchsorted(t,t[len(t)*j//10],'left')) for j in range(10)]+[len(t)] if len(t) else [0]*11

def node_counts(data):
    t,keys,groups,nodes,pos,_=data
    if len(nodes)==0:return np.array([],int),np.array([],int)
    codes,labels=pd.factorize(nodes,sort=False)
    stamps=np.cumsum(np.r_[True,t[1:]!=t[:-1]],dtype=np.int64)
    tokens=np.repeat(stamps,2 if pos is None else np.diff(pos))*len(labels)+codes
    _,ii=np.unique(tokens,return_index=True)
    counts=np.bincount(codes[ii],minlength=len(labels))
    return labels,counts

def prepare(data):
    t,keys,groups,nodes,pos,_=data
    if not len(nodes):return None
    codes,labels=pd.factorize(nodes,sort=False)
    stamps=np.cumsum(np.r_[True,t[1:]!=t[:-1]],dtype=np.int64)
    tokens=np.repeat(stamps,2 if pos is None else np.diff(pos))*len(labels)+codes
    _,ii=np.unique(tokens,return_index=True)
    ii.sort()
    return codes,labels,ii

def fold(data,prepared,train,lo,hi,cap):
    t,keys,groups,nodes,pos,_=data
    row=dict(train=train,start=lo,end=hi,cap=cap,test=hi-lo,eligible=0,timestamps=0,
             recurrent=0,retained=0,fitted=0,competing=0)
    if len(t)<300 or train==0 or hi<=lo:return row,np.array([],int)
    codes,labels,idx=prepared
    freq=np.bincount(keys[:train],minlength=len(groups))
    ids=np.flatnonzero(freq>=3)
    row['recurrent']=len(ids)
    if len(ids)>cap:
        if pos is None:
            ids=ids[np.lexsort((groups[ids,1],groups[ids,0],-freq[ids]))[:cap]]
        else:
            ids=np.array(sorted(ids,key=lambda j:(-freq[j],groups[j]))[:cap])
    row['retained']=len(ids)
    end=2*train if pos is None else pos[train]
    activity=np.bincount(codes[idx[:np.searchsorted(idx,end)]],minlength=len(labels))
    active=set(labels[activity>=6].tolist())
    if pos is None:
        ids=ids[np.fromiter((u in active and v in active for u,v in groups[ids].tolist()),bool)]
        if len(ids)<2:
            row['fitted']=len(ids);return row,np.array([],int)
    else:
        ids=np.array([j for j in ids if all(v in active for v in groups[j])],int)
    row['fitted']=len(ids)
    if pos is not None and len(ids):
        sizes=np.array([len(groups[i]) for i in ids])
        ids=ids[np.bincount(sizes)[sizes]>=2]
    row['competing']=len(ids)
    if len(ids):
        mask=np.zeros(len(groups),bool);mask[ids]=True
        selected=t[lo:hi][mask[keys[lo:hi]]]
        row.update(eligible=len(selected),timestamps=len(np.unique(selected)))
    return row,ids

def scan(data):
    t=data[0]
    borders=boundaries(t)
    prep=prepare(data)
    rows=[]
    for tag,cap,j in [('single5',5000,8),('single20',20000,8)]+[('rolling',20000,j) for j in range(5,10)]:
        a,b,c=borders[j-2],borders[j],borders[j+1] if tag=='rolling' else len(t)
        row,ids=fold(data,prep,a,b,c,cap)
        row.update(panel=tag,fold=j,n=len(t),source_n=data[-1],distinct=len(np.unique(t)) if not rows else rows[0]['distinct'])
        rows.append(row)
    return rows
def output_for(work,key):return work/(hashlib.sha256(key.encode()).hexdigest()[:20]+'.json')
def run(task,work):
    key,path,count,known=task
    dest=output_for(work,key)
    if dest.exists():return key,'cached'
    try:
        data=events(path,large=key in STREAM)
        rows=scan(data)
        for r in rows:r.update(dataset_id=key)
        dest.write_text(json.dumps(rows,default=int))
        return key,'ok'
    except Exception as exc:
        return key,str(exc)[:90]+traceback.format_exc()[-260:]
STREAM={'lanl:cyber1','citibike:trip-histories','gharchive:public-events','konect:edit-enwiktionary','rescan:zenodo-bluesky-v3','konect:link-dynamic-dewiki'}
def args():
    parser=argparse.ArgumentParser()
    parser.add_argument('store',type=Path)
    parser.add_argument('arrays',type=Path)
    parser.add_argument('work',type=Path)
    parser.add_argument('--workers',type=int,default=3)
    parser.add_argument('--all',action='store_true')
    return parser.parse_args()
if __name__=='__main__':
    opt=args()
    jobs=inventory(opt.store,opt.arrays)
    opt.work.mkdir(exist_ok=True,parents=True)
    jobs=[j for j in jobs if opt.all or not j[-1]]
    jobs.sort(key=lambda j:(j[-1],j[2]))
    with ProcessPoolExecutor(max_workers=opt.workers) as pool:
        todo=[pool.submit(run,j,opt.work) for j in jobs]
        for i,fut in enumerate(as_completed(todo),1):
            key,status=fut.result()
            if i%20==0 or status not in ('ok','cached'):print(i,key,status,flush=True)
    frames=[json.loads(output_for(opt.work,j[0]).read_text()) for j in jobs if output_for(opt.work,j[0]).exists()]
    print('completed',len(frames),'/',len(jobs))
    if len(frames)==len(jobs):
        pd.DataFrame(sum(frames,[])).to_csv(opt.work/'folds.csv',index=False)
