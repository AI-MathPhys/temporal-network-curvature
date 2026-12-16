"""Run only the official local simulator and record its diagnostics."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import time
import warnings
import numpy as np

os.environ['MPLBACKEND'] = 'Agg'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

parser = argparse.ArgumentParser()
parser.add_argument('--script', type=Path, required=True)
parser.add_argument('--organization', default='rotating')
parser.add_argument('--mechanism', default='single_cue')
parser.add_argument('--seed', type=int, default=20261211)
parser.add_argument('--report', type=Path, required=True)
args = parser.parse_args()
args.script = args.script.resolve()
args.report = args.report.resolve()
run_dir = args.report.parent / args.report.stem
run_dir.mkdir(parents=True, exist_ok=True)
os.chdir(run_dir)

spec = importlib.util.spec_from_file_location('submission', args.script)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.CONDITION_ORGANIZATION = args.organization
module.CONDITION_MECHANISM = args.mechanism
module.TRIAL_SEED = args.seed

original = module.robotarium.Robotarium
instances = []
class ObservedRobotarium(original):
    def __init__(self, **kwargs):
        assert kwargs.get('skip_initialization', False) is False
        super().__init__(**kwargs)
        instances.append(self)
        self.initialization_steps = self._iteration

module.robotarium.Robotarium = ObservedRobotarium
started = time.monotonic()
error = None
result = None
with warnings.catch_warnings(record=True) as caught:
    warnings.simplefilter('always')
    try:
        result = module.main()
    except Exception as exc:
        error = f'{type(exc).__name__}: {exc}'
report = {
    'organization': args.organization, 'mechanism': args.mechanism, 'seed': args.seed,
    'wall_seconds': time.monotonic() - started, 'exception': error,
    'warnings': sorted(set(str(w.message) for w in caught)), 'result': result,
    'simulator_errors': instances[-1]._errors if instances else None,
    'initialization_steps': instances[-1].initialization_steps if instances else None,
    'total_steps': instances[-1]._iteration if instances else None,
    'final_velocity_zero': bool((instances[-1]._velocities == 0).all()) if instances else False,
}
if result is not None:
    with np.load(run_dir / result['trajectory_file']) as trace:
        poses, controls = trace['poses'], trace['controls']
        centres = poses[:, :2] + 0.025 * np.stack([np.cos(poses[:, 2]), np.sin(poses[:, 2])], axis=1)
        min_separation = min(float(np.linalg.norm(centres[:, :, i] - centres[:, :, j], axis=1).min())
                             for i in range(8) for j in range(i + 1, 8))
        wheel_max = max(float(np.abs(controls[:, 0] - .055 * controls[:, 1]).max()),
                        float(np.abs(controls[:, 0] + .055 * controls[:, 1]).max()))
        report['trace_checks'] = {
            'finite': bool(np.isfinite(poses).all() and np.isfinite(controls).all()),
            'sample_count': len(poses), 'minimum_collision_centre_separation_m': min_separation,
            'maximum_wheel_rim_speed_m_s': wheel_max,
            'body_inside_arena': bool((np.abs(poses[:, 0]) <= 1.6 - .055).all()
                                      and (np.abs(poses[:, 1]) <= 1.0 - .055).all()),
        }
        assert min_separation > .135 and wheel_max <= .2 + 1e-12
        assert report['trace_checks']['finite'] and report['trace_checks']['body_inside_arena']
args.report.parent.mkdir(parents=True, exist_ok=True)
args.report.write_text(json.dumps(report, indent=2, allow_nan=False))
print(json.dumps({k:v for k,v in report.items() if k != 'result'}, indent=2))
raise SystemExit(1 if error or report['simulator_errors'] or report['warnings'] else 0)
