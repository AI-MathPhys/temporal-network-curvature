"""Official Robotarium simulator only. Retain protocol 1.3 initialization and barriers."""
from pathlib import Path
import os, json, random, time, argparse, tempfile, importlib.util, contextlib, io, warnings
from concurrent.futures import ProcessPoolExecutor,as_completed
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[k]='1'
os.environ['MPLBACKEND']='Agg'
import numpy as np
ROOT=Path(__file__).resolve().parents[3]
TEMPLATE=ROOT/'experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/template_v1_3.py'
ALLOC={'persistent':('600','600'),'rotating':('222','222'),'paired':('330','330'),'graded':('321','321'),'asymmetric':('330','321')}
NOISE={'single':('single_cue',3,.32),'three':('uncertain_evidence',3,.32),
       'fine':('uncertain_evidence',1,.12),'coarse':('uncertain_evidence',1,.38)}
def pairing(seed,arm):
    people=np.arange(2,8);np.random.default_rng(seed).shuffle(people)
    # Interleave allocation rounds and alternate asymmetric orientation by seed.
    spec=ALLOC[arm][::(-1 if seed%2 else 1)]
    seq=[[people[b*3+j] for c in range(6) for j,x in enumerate(v) if c<int(x)] for b,v in enumerate(spec)]
    return [[(b,int(seq[b][t])) for b in range(2)] for t in range(6)]
def trial(dest,seed,arm,regime):
    path=dest/f'{seed}-{arm}-{regime}.json'
    spec=importlib.util.spec_from_file_location('protocol',TEMPLATE)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    module.TRIAL_SEED=seed
    module.CONDITION_MECHANISM,module.MIN_CONF_OBS,module.GAUSS_SIGMA=NOISE[regime]
    module.build_pairings=lambda seed,_:pairing(seed,arm)
    base=module.robotarium.Robotarium
    instances=[]
    class Observed(base):
        def __init__(self,**kwargs):
            assert not kwargs['skip_initialization']
            super().__init__(**kwargs);instances.append(self)
    module.robotarium.Robotarium=Observed
    row=dict(seed=seed,arm=arm,regime=regime,split='calibration' if seed<821100 else 'holdout')
    before=time.perf_counter()
    try:
        with tempfile.TemporaryDirectory(dir=dest) as td,contextlib.chdir(td),contextlib.redirect_stdout(io.StringIO()),warnings.catch_warnings(record=True) as ws:
            warnings.simplefilter('always')
            result=module.main();r=instances[-1]
            with np.load(result['trajectory_file']) as trace:
                pose,cmd=trace['poses'],trace['controls']
                centres=pose[:,:2]+.025*np.stack([np.cos(pose[:,2]),np.sin(pose[:,2])],axis=1)
                sep=float(min(np.linalg.norm(centres[:,:,a]-centres[:,:,b],axis=1).min() for a in range(8) for b in range(a)))
                speed=float((abs(cmd[:,0])+.055*abs(cmd[:,1])).max())
                safe=bool((np.abs(pose[:,0])<=1.545).all() and (np.abs(pose[:,1])<=.945).all())
                stopped=bool((r._velocities==0).all())
                finite=bool(np.isfinite(pose).all() and np.isfinite(cmd).all())
            qc=not r._errors and stopped and safe and finite and sep>.135 and speed<=.20+1e-10 and result['schedule_complete']
            row.update(qc=bool(qc),errors=str(r._errors),warnings=len(ws),stopped=stopped,inside=safe,
                 min_sep=sep,wheel=speed,tour_s=result['tour_completion_s'],cues=result['n_beacon_encounters'],
                 arrived=result['uninformed_arrival_fraction'],confident=result['uninformed_confident_fraction'],
                 navigation_m=sum(result['travel_navigation_m']),tour_m=sum(result['travel_information_m']))
    finally:
        module.robotarium.Robotarium=base
        import matplotlib.pyplot as plt
        plt.close('all')
    path.write_text(json.dumps(row));return path.name,round(time.perf_counter()-before,1),row['qc']
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('destination',type=Path);parser.add_argument('--workers',type=int,default=5)
    args=parser.parse_args()
    dest=args.destination.resolve();dest.mkdir(parents=True,exist_ok=True)
    # Four calibration layouts. Ten unseen paired layouts. Each condition runs the entire controller.
    jobs=[(s,a,r) for s in [*range(821000,821004),*range(821100,821110)] for a in ALLOC for r in NOISE]
    with ProcessPoolExecutor(args.workers) as pool:
        fs=[pool.submit(trial,dest,*j) for j in jobs if not (dest/('-'.join(map(str,j))+'.json')).exists()]
        for k,f in enumerate(as_completed(fs)):print(k,*f.result(),flush=True)
