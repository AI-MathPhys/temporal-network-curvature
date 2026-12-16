"""Check every quality failure and quarantine pooled publication errors alone.
All comparisons still require complete matched blocks. Never repeat a trial."""
from continuation import *
import sys
def next_order():
    return next((r for r in rows if not (root/r['run_id']).exists()),None)
rows=design()[1]
while True:
    start=next_order()
    if not start or start['stage']!='F4':raise RuntimeError("unexpected stage")
    res=subprocess.run([sys.executable,'-u','continuation.py','run'])
    if res.returncode==0:break
    nxt=next_order()
    prev=rows[(nxt['order'] if nxt else len(rows)+1)-2]
    if prev['order']<start['order']:raise RuntimeError('no new result')
    p=root/prev['run_id']
    s=read(p/'summary.json')
    assert prev['stage']=='F4' and not eligible(s) and (s['phase_p95_ms']>3 or s['phase_median_ms']>1)
    assert s['mesh_connected'] and s['max_drift_ns']<=1000000 and s['clock_ok'] and s['max_clock_ms']<=8
    assert s['counts']['published']==800 and all(s['counts'].get(k,0)==0 for k in ('failed','clock_violation','drops'))
    assert read(p/'checksums.json')=={k:v for k,v in files(p).items() if k!='checksums.json'}
    subprocess.run([sys.executable,'flag.py',str(prev['order'])],check=True)
    if not nxt:
        subprocess.run([sys.executable,'-u','continuation.py','run'],check=True)
        break
