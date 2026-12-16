"""Run python verify.py from the extracted archive. No dependencies or network."""
import csv,hashlib,json,statistics
from pathlib import Path
root=Path(__file__).resolve().parent
for name,digest in json.loads((root/'SHA256.json').read_text()).items():
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
report=json.loads((root/'results.json').read_text())
rows=list(csv.DictReader((root/'trials-audit.csv').open()))
assert [int(x['order']) for x in rows]==list(range(1,253))
assert sum(r['pass_qc']=='True' for r in rows)==247
assert sum(r['analysis']=='included' for r in rows)==228
for label,f in report['fleets'].items():
    blocks={}
    for r in rows:
        if r['fleet']!=label or r['analysis']!='included':continue
        assert r['pass_qc']=='True' and int(r['eligible'])==101600
        assert r['block'] not in report['excluded_blocks']
        b=blocks.setdefault(r['block'],{})
        assert r['schedule'] not in b
        b[r['schedule']]=int(r['on_time'])
    assert len(blocks)==f['strict_complete'] and all(len(b)==4 for b in blocks.values())
    for x in f['comparisons']:
        diffs={name:b['curvature_guided']-b[x['control']] for name,b in blocks.items()}
        assert diffs==x['paired_counts']
        d=list(diffs.values())
        assert sum(v>0 for v in d)==x['wins']
        assert abs(statistics.mean(d)/1016-x['mean_gain_pp'])<1e-10
        # Count/reflect signed sums with the observed or larger absolute imbalance.
        delta=(sum(map(abs,d))-abs(sum(d)))//2
        ways={0:1}
        for v in d:
            for value,n in list(ways.items()):
                i=value+abs(v)
                if i<=delta:ways[i]=ways.get(i,0)+n
        assert min(1,2*sum(ways.values())/(2**len(d)))==x['p']
    p=0
    for i,x in enumerate(sorted(f['comparisons'],key=lambda a:a['p'])):
        p=max(p,min(1,(3-i)*x['p']))
        assert p==x['holm_p']
    print(label,len(blocks),'blocks verified')
