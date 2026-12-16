from pathlib import Path
import csv,statistics,itertools,math
base=Path('results')
def load(name):
    with (base/(name+'.csv')).open() as f:return list(csv.DictReader(f))
rows=load('trials')
assert len(rows)==809 and [int(r['order']) for r in rows]==list(range(1,810))
def sample(r,strict=False):
    return r['n_nodes']=='128' and r['val_cap']=='1' and r['complete_strict' if strict else 'complete_shared']=='True'
def scores(arm,strict=False):
    return {r['block_id']:int(r['on_time']) for r in rows if sample(r,strict) and r['schedule']==arm}
for strict in [False,True]:
    g=scores('curvature_guided',strict)
    for x in ['staggered','grouped_staggered','delay_aware']:
        c=scores(x,strict)
        assert g.keys()==c.keys()
        ds=[g[k]-c[k] for k in g]
        p=sum(abs(sum(a*b for a,b in zip(signs,ds)))>=abs(sum(ds)) for signs in itertools.product([-1,1],repeat=len(ds)))/2**len(ds)
        rec,=[r for r in load('comparisons') if r['sample']==('strict' if strict else 'shared') and r['capacity']=='1' and r['peers']=='128' and r['competitor']==x]
        assert float(rec['sign_flip_p'])==p and math.isclose(float(rec['gain_pp']),statistics.mean(ds)/1016)
        print(strict,x,len(ds),sum(ds),p)
