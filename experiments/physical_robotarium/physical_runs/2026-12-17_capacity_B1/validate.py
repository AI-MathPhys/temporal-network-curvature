"""Run the exact standalone entry points locally. Observe without changing the dynamics."""
import concurrent.futures
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import warnings
from build import ROOT, digest


def worker(p):
    import rps.robotarium as lab
    import numpy as np
    robots = []
    original = lab.Robotarium

    class Observe(original):
        def __init__(self, **kwargs):
            assert kwargs['skip_initialization'] is False and kwargs['number_of_robots']==8
            self.init_min = 99.
            self.init_max = np.zeros(2)
            super().__init__(**kwargs)
            self.start_steps = self._iteration
            robots.append(self)

        def step(self):
            if self.initializing:
                x = self._poses
                c = x[:2]+self.COLLISION_OFFSET*np.array([np.cos(x[2]), np.sin(x[2])])
                i,j = np.triu_indices(8,1)
                self.init_min = min(self.init_min, float(np.linalg.norm(c[:,i]-c[:,j],axis=0).min()))
                self.init_max = np.maximum(self.init_max,np.abs(x[:2]).max(axis=1))
            super().step()

    lab.Robotarium = Observe
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter('always')
        runpy.run_path(str(p),run_name="__main__")
    r, = robots
    obs = dict(sha256=digest(p), initialization_steps=r.start_steps, total_steps=r._iteration,
               total_s=r._iteration*r.TIME_STEP, stopped=bool((r._velocities==0).all()),
               errors=r._errors, warnings=sorted(set(str(w.message) for w in caught)),
               init_min_center_m=r.init_min, init_max_abs_xy=r.init_max.tolist(),
               final_after_stop=r._poses.tolist())
    Path("observed.json").write_text(json.dumps(obs,indent=2,allow_nan=False))
    assert obs["stopped"] and obs["total_s"]<=600 and not obs["errors"] and not obs["warnings"]


def run(row):
    d = ROOT/"work"/row["name"]
    d.mkdir(exist_ok=True,parents=True)
    p = ROOT/row["file"]
    assert digest(p)==row["sha256"]
    with (d/"stdout.log").open("w",encoding="utf8") as f:
        try:
            rc = subprocess.run([sys.executable, "-B", str(ROOT/"validate.py"), "worker", str(p)],
                cwd=d, env=dict(os.environ,MPLBACKEND="Agg",OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",
                                MKL_NUM_THREADS="1"),stdout=f,stderr=subprocess.STDOUT,timeout=300).returncode
        except subprocess.TimeoutExpired:
            rc = -1
    print(p.stem, rc, flush=True)
    return rc


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    if sys.argv[1:2]==["worker"]:
        worker(Path(sys.argv[2]))
    else:
        plan=json.loads((ROOT/"plan.json").read_text())
        if digest(ROOT/"controller.py")!=plan["template_sha256"]:
            raise ValueError("Template changed")
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            codes=list(pool.map(run,plan["trials"]))
        print("Simulator processes succeeded",codes.count(0),"/",len(codes))
        sys.exit(int(any(codes)))
