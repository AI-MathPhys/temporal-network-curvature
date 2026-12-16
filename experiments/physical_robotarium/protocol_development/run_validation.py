"""Bounded local simulator regression suite; never connects to Robotarium."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import numpy as np

root = Path(__file__).resolve().parent
script = root / 'submit_physical_template.py'
if not script.exists():
    script = root / 'source/experiments/physical_robotarium/submit_physical_template.py'
reports = root / 'checks'
reports.mkdir(exist_ok=True)

def run(job):
    org, mech, seed, suffix = job
    name = f'{org}_{mech}_{seed}{suffix}'
    report = reports / (name + '.json')
    with (reports / (name + '.log')).open('w') as log:
        proc = subprocess.run([sys.executable, str(root / 'check_submission.py'),
                               '--script', str(script), '--organization', org,
                               '--mechanism', mech, '--seed', str(seed),
                               '--report', str(report)], stdout=log, stderr=subprocess.STDOUT,
                              timeout=120)
    result = json.loads(report.read_text())
    assert proc.returncode == 0, f'{name}: {result}'
    assert result['final_velocity_zero']
    assert result['result']['n_beacon_encounters'] > 0
    assert result['total_steps'] * .033 < 240, 'Increase duration estimate'
    print(f"PASS {name}: errors={result['simulator_errors']}, stopped={result['final_velocity_zero']}", flush=True)
    return name, result

jobs = [(o, m, seed, '') for o in ('persistent', 'rotating')
        for m in ('single_cue', 'uncertain_evidence') for seed in (20261211, 20261212, 20261213)]
results = {}
with ThreadPoolExecutor(max_workers=2) as pool:
    for future in as_completed([pool.submit(run, j) for j in jobs]):
        name, result = future.result()
        results[name] = result

# Information-phase movement must be identical across mechanisms for a fixed arm/seed.
for org in ('persistent', 'rotating'):
    for seed in (20261211, 20261212, 20261213):
        names = [f'{org}_{m}_{seed}' for m in ('single_cue', 'uncertain_evidence')]
        paths = [reports / n / results[n]['result']['trajectory_file'] for n in names]
        with np.load(paths[0]) as a, np.load(paths[1]) as b:
            assert np.array_equal(a['poses'][:2183], b['poses'][:2183])

name, replay = run(('rotating', 'single_cue', 20261211, '_replay'))
assert replay['result'] == results['rotating_single_cue_20261211']['result']
summary = {
    'execution_environment': 'official local Robotarium simulator, full initialization enabled',
    'source_revision': 'a731aa594a8215e4f882b3e138a995542184d5cb',
    'simulator_revision': '2b1b6136a242c164e53081b794ebf10d904cbaae',
    'submission_sha256': hashlib.sha256(script.read_bytes()).hexdigest(),
    'validated_conditions': 4, 'seeds_per_condition': 3, 'full_trials': 12,
    'additional_replay': True, 'exact_replay_passed': True,
    'information_trajectories_matched_across_mechanisms': True,
    'max_simulated_duration_including_initialization_s': max(r['total_steps'] * .033 for r in results.values()),
    'minimum_collision_centre_separation_m': min(r['trace_checks']['minimum_collision_centre_separation_m'] for r in results.values()),
    'maximum_wheel_rim_speed_m_s': max(r['trace_checks']['maximum_wheel_rim_speed_m_s'] for r in results.values()),
    'all_runs_stopped': True, 'all_simulator_error_counts_zero': True,
    'runs': [{k:v for k,v in r.items() if k != 'result'} for r in results.values()],
    'limitations': ['Local simulation is not a physical execution or facility approval.',
                    'Controller revision requires fresh calibration before confirmatory inference.',
                    'Facility return of custom output files must be confirmed before physical execution.']
}
(root / 'validation_report.json').write_text(json.dumps(summary, indent=2))
print(json.dumps({k:v for k,v in summary.items() if k != 'runs'}, indent=2))
