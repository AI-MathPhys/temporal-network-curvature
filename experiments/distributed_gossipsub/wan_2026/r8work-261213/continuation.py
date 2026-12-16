"""Keep unverified holdouts as missing, without retrying or using them in comparisons."""
from shared_study import *
import shared_guarded as guarded, shared_study, math,time,subprocess
from guard import usage_update,status
from workers import private
root=Path("measurements")
locked="f7039fdc0230a290db6b1c43ee1c7867184adb78a3433cc00cd0a03bed2c6ea7"
def pinned():
    assert sha(root/'amendment.json')=='5bde9ccad56b0b233c618e1d1c7c7259390eb95236ea8df2cc94853060140b86'
    assert sha(root/'predictions.json')==locked==Path('phase-lock.sha256').read_text().strip()
    return read(root/'exclusions.json')
def files(p):return {x.name:sha(x) for x in p.iterdir()}
def exclude288():
    r=design()[1][287]
    p=root/r['run_id']
    assert r['order']==288 and r['run_id']=='full_F2_r07_k8_delay_aware'
    assert read(p/'manifest.json')['trial']==r and len(list(p.glob('*.jsonl.gz')))==8 and not (p/'post.json').exists()
    write(root/'exclusions.json',{p.name:dict(order=288,reason='Two SSH banner timeouts at post-run tracking. Missing clock series and drift. All raw logs kept. No rerun. Exclude full matched block from analysis.',files=files(p))})
def checked(root,row,*args,**kwargs):
    if row['run_id'] in excluded:
        check(row['requires_prediction_lock'] and files(root/row['run_id'])==excluded[row['run_id']]['files'],'unverified data changed')
        return None
    return verify(root,row,*args,**kwargs)
rawclocks=controller.clocks
def retry_post(cmds,limit):
    # Only retry a failed SSH read of the post-run clock, never a measured value.
    for i in range(3):
        try:return rawclocks(cmds,limit)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired):
            if i==2 or not math.isinf(limit):raise
            with Path('post-retries.log').open('a') as f:print(time.time(),i+1,file=f)
            time.sleep(2)
def live(stage):
    assert not status()['stop'] and not (private/'finish').exists()
    pinned()
    import sys
    sys.argv=['shared_guarded.py',stage,'350' if stage=='F2' else '210',locked]
    shared_study.verify=checked
    controller.clocks=retry_post
    guarded.main()
def run():
    cfg,rows=design()
    for stage in ['F2','F3','F4']:
        batch=[r for r in rows if r['stage']==stage]
        if not all((root/r['run_id']).exists() for r in batch):
            subprocess.run([sys.executable,'-u','continuation.py',stage],check=True)
        for r in batch:
            if r['run_id'] in excluded:continue
            p=root/r['run_id']
            assert (p/'checksums.json').exists() and eligible(read(p/'summary.json'))
        print("Completed",stage,status(),flush=True)
    assert len(rows)==809 and all((root/r['run_id']/'manifest.json').exists() for r in rows)
    (private/'finish').touch(exist_ok=False)
    print('All 809 assigned trials recorded, teardown signaled',flush=True)
if __name__=='__main__':
    import sys
    if sys.argv[1]=='exclude288':exclude288()
    else:
        excluded=pinned()
        if sys.argv[1]=='run':run()
        else:live(sys.argv[1])
