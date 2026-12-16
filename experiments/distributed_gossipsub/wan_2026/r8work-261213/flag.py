import sys
from continuation import *
i=int(sys.argv[1])
r=design()[1][i-1]
p=root/r['run_id']
s=read(p/'summary.json')
assert r['requires_prediction_lock'] and not eligible(s) and not s['quality_ok']
reasons=[]
if s['counts'].get('clock_violation',0):reasons.append("Timestamp ordering exceeded permitted uncertainty")
if not s['clock_ok']:reasons.append('Clock bound exceeded')
if s['max_drift_ns']>1e6:reasons.append('Clock drift exceeded')
if s['phase_p95_ms']>3 or s['phase_median_ms']>1:reasons.append('Pooled timing failed')
if s['counts'].get('drops',0):reasons.append('Trace drops')
if not s['mesh_connected']:reasons.append('Disconnected mesh')
assert reasons
a=pinned()
assert p.name not in a
a[p.name]=dict(order=i,reason='. '.join(reasons)+'. No rerun. Exclude full matched block.',files=files(p))
file=root/'exclusions.json'
file.rename(root/f'exclusions_before_{i}.json')
write(file,a)
print(p.name,reasons)
