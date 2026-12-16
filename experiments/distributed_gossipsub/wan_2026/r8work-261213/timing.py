"""Timing checks without reading or exporting delivery rates."""
import csv,statistics
from pathlib import Path
from study import design,read
from core.design import REGIONS
def steal(r):
    b,a=[[int(v) for v in r[t]['cpu'].split()[1:9]] for t in ['before','after']]
    return 100*(a[7]-b[7])/(sum(a)-sum(b))
def timing():
    rows=[]
    for r in design()[1]:
        p=Path('measurements')/r['run_id']
        if not (p/'checksums.json').exists():continue
        s=read(p/'summary.json')
        counters=read(p/'resources.json')
        for h in s['host_stats']:
            i=h['slot']
            rows.append(dict(order=r['order'],trial=r['run_id'],strict_trial=s['quality_ok'],slot=i,region=REGIONS[i],
                median_ms=h['median_ms'],p95_ms=h['p95_ms'],host_timing_ok=h['median_ms']<=1 and h['p95_ms']<=3,
                cpu_steal_pct=round(steal(counters[i]),3),pooled_p95_ms=s['phase_p95_ms'],pooled_median_ms=s['phase_median_ms'],
                clock_bound_ms=s['max_clock_ms'],max_drift_ms=s['max_drift_ns']/1e6))
    with Path('timing.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
    print(len(rows)//8,'measured,',sum(int(r['strict_trial']) for r in rows)//8,'strict passes')
    for slot in range(8):
        x=[r for r in rows if r['slot']==slot]
        print(slot, REGIONS[slot],sum(not r['host_timing_ok'] for r in x),'misses, max p95 ms',max(r['p95_ms'] for r in x),'mean steal %',round(statistics.mean(r['cpu_steal_pct'] for r in x),2))
if __name__=='__main__':timing()

