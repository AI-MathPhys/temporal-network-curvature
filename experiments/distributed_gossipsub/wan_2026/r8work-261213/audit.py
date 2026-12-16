"""Recompute and audit the 809 assigned runs, excluding whole incomplete blocks."""
import continuation as ct
import shared_study as st
from shared_rule import eligible
import sys, csv, statistics as stats, json
from pathlib import Path
from collections import defaultdict,Counter
from concurrent.futures import ProcessPoolExecutor
root=ct.root
out=Path("results")
def csvout(name,rows):
    with (out/name).open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
def recheck(r):
    d=root/r['run_id']
    if not (d/'summary.json').exists():
        assert r['run_id'] in ct.pinned()
        return False
    a=st.read(d/'summary.json')
    b=st.controller.summarize(d,st.read(Path('proposed/protocol.json')))
    assert a==json.loads(json.dumps(b)),r['run_id']
    return True
def audit():
    ct.excluded=ct.pinned()
    st.verify=lambda root,row,cfg,meta,phases,deep:ct.checked(root,row,cfg,meta,phases,False)
    st.report=lambda rows:len(rows)
    sys.argv=['shared_study.py','report','measurements','--lock-sha256',ct.locked]
    st.main()
    cfg,rows=st.design()
    assert len(rows)==809
    assert (root/'predictions.json').stat().st_mtime < (root/rows[39]['run_id']/'manifest.json').stat().st_mtime
    for row in rows:
        p=root/row['run_id']
        assert st.read(p/'manifest.json')['trial']==row
        if (p/'summary.json').exists():assert eligible(st.read(p/'summary.json')) == (row['run_id'] not in ct.excluded)
        else:assert row['run_id'] in ct.excluded
    with ProcessPoolExecutor(max_workers=5) as pool:
        done=list(pool.map(recheck,rows,chunksize=4))
    print('Raw summaries recomputed',sum(done),flush=True)
    return rows
def tabulate(rows):
    excluded=ct.pinned()
    trial=[]
    blocks=defaultdict(dict)
    for r in rows:
        name=r['run_id']
        p=root/name
        s=st.read(p/'summary.json') if (p/'summary.json').exists() else {}
        item={k:r[k] for k in ['order','run_id','block_id','stage','n_nodes','val_cap','schedule','replicate']}
        item.update(eligible=name not in excluded,reason=excluded.get(name,{}).get('reason',''),strict=s.get('quality_ok',''),clock_ms=s.get('max_clock_ms',''),p95_ms=s.get('phase_p95_ms',''),median_ms=s.get('phase_median_ms',''),max_drift_ns=s.get('max_drift_ns',''),attempts=s.get('counts',{}).get('attempt',''),on_time=s.get('counts',{}).get('on_time',''),eligible_deliveries=800*(r['n_nodes']-1),deadline_pct=100*s['deadline_reach'] if s else '',low_pct=100*s['deadline_interval'][0] if s else '',high_pct=100*s['deadline_interval'][1] if s else '')
        trial.append(item)
        if r['requires_prediction_lock']:blocks[r['block_id']][r['schedule']]=item
    complete=[]; contrasts=[]; means=[]; paired=[]
    assert len(blocks)==110 and all(len(b)==7 for b in blocks.values())
    for key,b in blocks.items():
        a=b['staggered']
        allok=all(x['eligible'] for x in b.values())
        strict=all(x['strict'] for x in b.values())
        complete.append(dict(block=key,peers=a['n_nodes'],capacity=a['val_cap'],shared=allok,strict=strict,excluded_orders=' '.join(str(x['order']) for x in b.values() if not x['eligible'])))
        for x in b.values():x.update(complete_shared=allok,complete_strict=strict)
    for x in trial:x.setdefault('complete_shared','');x.setdefault('complete_strict','')
    for group in ['shared','strict']:
        for n,k in sorted({(b['peers'],b['capacity']) for b in complete}):
            ids=[b['block'] for b in complete if b[group] and (b['peers'],b['capacity'])==(n,k)]
            bs=[blocks[i] for i in ids]
            row=dict(sample=group,peers=n,capacity=k,blocks=len(bs))
            for arm in [*st.ARMS,'regular','synchronized','bursty']:
                row[arm]=stats.mean(b[arm]['deadline_pct'] for b in bs) if bs else ''
            means.append(row)
            if not bs:continue
            for arm in st.ARMS[:-1]:
                pairs=[(b['curvature_guided'],b[arm]) for b in bs]
                ds=[a['deadline_pct']-b['deadline_pct'] for a,b in pairs]
                for key,(a,b),diff in zip(ids,pairs,ds,strict=True):
                    paired.append(dict(sample=group,block=key,peers=n,capacity=k,competitor=arm,guided_pct=a['deadline_pct'],control_pct=b['deadline_pct'],delta_pp=diff))
                contrasts.append(dict(sample=group,peers=n,capacity=k,blocks=len(ds),competitor=arm,guided_pct=row['curvature_guided'],control_pct=row[arm],gain_pp=stats.mean(ds),wins=sum(d>0 for d in ds),ties=ds.count(0),clock_lower_pp=stats.mean(a['low_pct']-b['high_pct'] for a,b in pairs),clock_upper_pp=stats.mean(a['high_pct']-b['low_pct'] for a,b in pairs),sign_flip_p=st.exact([d/100 for d in ds]),holm_p=''))
    primary=sorted([r for r in contrasts if r['sample']=='shared' and r['peers']==128 and r['capacity']==1],key=lambda x:x['sign_flip_p'])
    highest=0
    assert len(primary)==3
    for i,r in enumerate(primary):
        highest=max(highest,min(1,(3-i)*r['sign_flip_p']))
        r['holm_p']=highest
    out.mkdir(exist_ok=True)
    for name,ls in [('trials',trial),('blocks',complete),('comparisons',contrasts),('paired',paired),('delivery',means)]:
        csvout(name+'.csv',ls)
    summary=dict(assigned=len(trial),eligible=sum(x['eligible'] for x in trial),strict=sum(x['strict']==True for x in trial),shared_blocks=sum(x['shared'] for x in complete),strict_blocks=sum(x['strict'] for x in complete),primary=primary,phase_file_sha256=ct.locked)
    (out/'audit.json').write_text(json.dumps(summary,indent=2))
    print(summary)
if __name__=='__main__':
    tabulate(audit())
