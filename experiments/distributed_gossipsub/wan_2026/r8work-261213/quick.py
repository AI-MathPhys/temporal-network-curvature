from continuation import *
from collections import defaultdict
def summarize(rows,strict=False):
    blocks=defaultdict(dict)
    for r in rows:
        if not r['requires_prediction_lock']: continue
        p=root/r['run_id']
        if not (p/'checksums.json').is_file():continue
        s=read(p/'summary.json')
        if not eligible(s) or (strict and not s['quality_ok']):continue
        blocks[(r['n_nodes'],r['val_cap'],r['replicate'])][r['schedule']]=s['deadline_reach']*100
    cells=defaultdict(list)
    for (n,k,j),block in blocks.items():
        if len(block)==7:cells[n,k].append(block)
    for (n,k),bs in sorted(cells.items()):
        print(n,k,len(bs),[round(statistics.mean(b[arm] for b in bs),3) for arm in ARMS], [sum(b[ARMS[-1]]>b[arm] for b in bs) for arm in ARMS[:-1]])
if __name__=='__main__':
    pinned()
    rows=design()[1]
    print(ARMS)
    summarize(rows)
    print('Strict')
    summarize(rows,True)
