"""Verify that an ordered head is not undercut later in a large source."""
from support import *
import struct,zlib
def times(path):
    if path.suffix!='.zst':
        with np.load(path,allow_pickle=False) as z:yield z['time']
        return
    with ar.input_stream(str(path),compression='zstd') as s:
        k=struct.unpack('<4s5H3I2H',s.read(30))
        assert s.read(k[-2])==b'time.npy' and k[3] in (0,8)
        extra=s.read(k[-1])
        size=struct.unpack('<HHQQ',extra)[-1] if k[7]==4294967295 else k[7]
        decoder=zlib.decompressobj(-15) if k[3] else None
        buf=b'';dtype=None
        while size:
            data=s.read(min(1024**2,size))
            assert data
            size-=len(data)
            buf+=decoder.decompress(data) if decoder else data
            if dtype is None:
                h=io.BytesIO(buf)
                version=np.lib.format.read_magic(h)
                shape,_,dtype=(np.lib.format.read_array_header_1_0 if version==(1,0) else np.lib.format.read_array_header_2_0)(h)
                buf=buf[h.tell():]
            end=(len(buf)//dtype.itemsize)*dtype.itemsize
            yield np.frombuffer(buf[:end],dtype)
            buf=buf[end:]
        assert len(buf)==0
def check(job):
    name,path,n,_=job
    if n<=1000000:return 'full_source'
    if name in STREAM or name=='rescan:global-fishing-watch-events':return 'full_rank_selection'
    total=0;last=-np.inf;cut=None
    for t in times(path):
        if not len(t):continue
        assert np.isfinite(t).all()
        if total<=1000000:
            head=t[:1000001-total]
            if head[0]<last or (np.diff(head)<0).any():return 'full_rank_selection'
            last=head[-1]
            if total+len(t)>1000000:cut=last
        if cut is not None and np.any(t[max(0,1000001-total):]<cut):return 'check_tail'
        total+=len(t)
    assert total==n
    return 'ordered_prefix_verified'
if __name__=='__main__':
    opt=args()
    out=[]
    for j in inventory(opt.store,opt.arrays):
        status=check(j)
        if status=='check_tail':print('review',j[0],flush=True)
        out.append([j[0],status])
    table=pd.DataFrame(out,columns=[ID,'prefix_check'])
    table.to_csv(opt.work/'prefix.csv',index=False)
    print(table.prefix_check.value_counts())
