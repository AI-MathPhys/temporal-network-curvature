"""Post-hoc training-only placement sensitivity. No additional live runs or tuning of the locked phases."""
from cal2 import *
import numpy as np
spec = read(root/"phases.json")
setting=tuple(spec["setting"])
assert setting==(400,20)
rows=training(setting)
assert all(x["run_id"] in spec["calibration"] for x in rows)
b=sample_blocks(root,rows).reshape(-1,16)
assert np.isfinite(b).sum()==200*31*16
# Evaluate exactly the same 200 training periods for each variant.
ii,jj=np.where(np.isfinite(b))
def loss(ph):
    bins=((b[ii,jj]+np.array(ph)[jj])//20).astype(int)%20
    counts=np.bincount(ii*20+bins)
    return 100*np.maximum(counts-1,0).sum()/len(ii)
def assign(order):
    return [order.index(pub)*25 for pub in range(16)]
even=list(range(16))
rng=random.Random(seed+9966)
results=[]
for label,ph in [('frozen_guided',spec["fit"]["phases_ms"]),('alternating_sites',assign(even)),
                 ('grouped_by_site',assign(even[::2]+even[1::2]))]+[('random_'+str(j),assign(rng.sample(even,16))) for j in range(100)]:
    scores=[loss((np.array(ph)+offset)%400) for offset in (0,5,10,15)] if label!='frozen_guided' else [loss(ph)]*4
    results.append(dict(schedule=label,phases=' '.join(map(str,ph)),unshifted=scores[0],best_rotation=min(scores),worst_rotation=max(scores)))
csvout('training_sensitivity.csv',results)
print(results[:3])
print('Unshifted shuffled min, median, max',np.percentile([x['unshifted'] for x in results[3:]],[0,50,100]))
print('Best shuffled including rotation',min(x['best_rotation'] for x in results[3:]))
