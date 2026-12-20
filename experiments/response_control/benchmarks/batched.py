"""Secondary pilot-defined batching-only menu. Freeze before reset holdout."""
from benchmarks.loopback import *
def lock():
    cfg=json.loads((OUT/'loopback_lock.json').read_text())
    Y=np.array(cfg['menu'])[:len(RECIPE)]
    w,reg,dual=solve(Y)
    cfg.update(policies=dict(A=int(Y[:,0].argmax()),B=int(Y[:,1].argmax()),R=int(regret(Y).max(1).argmin())),
               mixture=w.tolist(),menu=Y.tolist(),pilot_regret=reg,
               code_hash=hashlib.sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest())
    dump(cfg,'batch_lock.json')
    print(cfg['mixture'],cfg['policies'])
def switched():
    cfg=json.loads((OUT/'batch_lock.json').read_text())
    assert cfg['code_hash']==hashlib.sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest()
    assert not (OUT/'switching.csv').exists()
    rows=[];P=patterns();w=np.array(cfg['mixture'])
    h=Harness()
    try:
        for b in range(cfg['blocks']):
            delays=flight('batched',b,6)
            rng=stream('batch',b)
            choices={str(j):[P[j]]*6 for j in range(len(w)) if w[j]>1e-10}
            choices['switch']=P[rng.choice(len(w),size=6,p=w)]
            for j in rng.permutation(list(choices)):
                rows.append(dict(block=b,mode='batched',policy=j,**h.trial(choices[j],delays,True)))
        save(rows,'switching.csv')
    finally:h.close()
if __name__=='__main__':
    if sys.argv[1]=='lock':lock()
    elif sys.argv[1]=='test':switched()
