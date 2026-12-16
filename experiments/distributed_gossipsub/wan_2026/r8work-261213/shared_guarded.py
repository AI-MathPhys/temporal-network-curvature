from pathlib import Path
import sys,subprocess,time,os,json
from workers import hosts,key,private
inventory=private/'wg.json'
from guard import status,usage_update
import study as original_plan
import shared_study as study
def main():
    folder=Path('measurements')
    stage=sys.argv[1]
    assert stage in ['F0','F1','F2','F3','F4']
    assert original_plan.metadata(*study.design())==study.read(Path('proposed/design.json'))
    args=['study.py','live',str(folder),'--stage',stage,'--limit',str(int(sys.argv[2])),'--inventory',str(inventory),'--key',str(key),'--known-hosts',str(hosts)]
    if stage>='F2':
        assert len(sys.argv)==4
        args+=['--lock-sha256',sys.argv[3]]
    sys.argv=args
    original=study.controller.trial
    def guarded(path,cfg,r,binary,dep,phases=None):
        if status()['stop']:raise RuntimeError('teardown reserve reached')
        for x in range(4):
            try:
                summary=original(path,cfg,r,binary,dep,phases=phases)
                break
            except (RuntimeError,ValueError,subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
                if (path/'manifest.json').exists() or x==3 or status()['stop']:raise
                if path.exists():
                    if any(f.suffix!='.stderr' for f in path.iterdir()):raise
                    dest=Path('prestart')/(path.name+'_'+str(time.time_ns()))
                    dest.parent.mkdir(exist_ok=True)
                    path.rename(dest)
                print('prestart failed',r['run_id'],type(exc).__name__,flush=True)
                time.sleep(15)
        cost=usage_update(path)
        rec=dict(order=r['order'],trial=r['run_id'],pass_qc=summary['quality_ok'],shared_eligible=study.eligible(summary),clock_ms=summary['max_clock_ms'],p95=max(x['p95_ms'] for x in summary['host_stats']),**cost)
        with Path('progress.jsonl').open('a') as f:f.write(json.dumps(rec)+'\n')
        if r['order']%10==0 or not summary['quality_ok']:print(rec,flush=True)
        return summary
    study.controller.trial=guarded
    study.main()
if __name__=='__main__':main()
