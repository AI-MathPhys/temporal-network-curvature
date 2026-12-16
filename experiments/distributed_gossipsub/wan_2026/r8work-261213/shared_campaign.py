"""Run each preplanned stage once, with automatic shutdown only on success."""
from shared_rule import eligible
import time,subprocess,sys,json
from pathlib import Path
from workers import private
from guard import status
from study import sha,design
root=Path('measurements')
lock=Path('phase-lock.sha256')
def run(*args):
    if (private/'finish').exists() or status()['stop']: raise RuntimeError('closing')
    subprocess.run([sys.executable,'-u',*args],check=True)
if __name__=='__main__':
    rows=design()[1]
    for stage in ['F0','F1','F2','F3','F4']:
        study=[r for r in rows if r['stage']==stage]
        if stage=='F2' and not lock.exists():
            run('shared_study.py','freeze','measurements')
            with lock.open('x') as f:f.write(sha(root/'predictions.json')+'\n')
            print('Locked',lock.read_text(),flush=True)
        extra=[] if stage<'F2' else [lock.read_text().strip()]
        if not all((root/r['run_id']/'checksums.json').is_file() for r in study):
            run('shared_guarded.py',stage,str(len(study)),*extra)
        assert all((root/r['run_id']/'checksums.json').is_file() and eligible(json.loads((root/r['run_id']/'summary.json').read_text())) for r in study)
        print('Stage completed',stage,len(study),status(),flush=True)
    assert len(rows)==809
    (private/'finish').touch(exist_ok=False)
    print("All trials recorded, notified teardown monitor",flush=True)
