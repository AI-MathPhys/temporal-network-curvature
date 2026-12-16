"""Local-only stress check of the official initializer, with a test watchdog."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import random
import subprocess
import sys
os.environ['MPLBACKEND'] = 'Agg'
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--seed', type=int)
args = parser.parse_args()

if args.seed is None:
    seeds = [310017, 20261211] + list(range(510001, 510031))
    def run(seed):
        with (ROOT / f'init_{seed}.log').open('w') as f:
            try:
                p = subprocess.run([sys.executable, __file__, '--seed', str(seed)], stdout=f, stderr=subprocess.STDOUT, timeout=100)
                return {'seed': seed, 'returncode': p.returncode}
            except subprocess.TimeoutExpired:
                return {'seed': seed, 'returncode': -1}
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(run, seeds))
    for row in rows:
        path = ROOT / f"init_{row['seed']}.json"
        if path.exists():
            row.update(json.loads(path.read_text()))
    (ROOT / 'initialization_stress.json').write_text(json.dumps(rows, indent=2))
    print(json.dumps(rows, indent=2))
else:
    spec = importlib.util.spec_from_file_location('submission', ROOT.parent / 'submit_physical_template.py')
    s = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(s)
    random.seed(args.seed)
    np.random.seed(args.seed)
    class BoundedSimulation(s.robotarium.Robotarium):
        def step(self):
            if self._iteration * .033 > 180:
                self.set_velocities(np.arange(8), np.zeros((2, 8)))
                super().step()
                raise TimeoutError('Official initialization exceeded 180 simulated seconds')
            super().step()
    result = {'seed': args.seed}
    try:
        r = BoundedSimulation(number_of_robots=8, initial_conditions=s.initial_layout(args.seed),
                              show_figure=False, sim_in_real_time=False, skip_initialization=False)
        result.update(initialization_s=r._iteration*.033, errors=r._errors)
        r.get_poses()
        r.set_velocities(np.arange(8), np.zeros((2, 8)))
        r.step()
        r.debug()
    except Exception as exc:
        result['error'] = repr(exc)
    (ROOT / f'init_{args.seed}.json').write_text(json.dumps(result))
    print(json.dumps(result))
    raise SystemExit(1 if result.get('error') or result.get('errors') else 0)
