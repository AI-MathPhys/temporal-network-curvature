"""Engineering checks before the new calibration freeze; no hardware APIs."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'development_v1_3' / 'clearance_checks'
OUT.mkdir(exist_ok=True)
jobs = [(s, o, m) for s in (310017, 20261211, 610001, 610006) for o in ('persistent', 'rotating')
        for m in ('single_cue', 'uncertain_evidence')]


def run(job):
    seed, organization, mechanism = job
    name = f'{organization}_{mechanism}_{seed}'
    with (OUT / (name + '.log')).open('w') as log:
        p = subprocess.run([sys.executable, str(ROOT / 'check_submission_v1_3.py'), '--script',
                            str(ROOT / 'submit_physical_template.py'), '--seed', str(seed),
                            '--organization', organization, '--mechanism', mechanism,
                            '--report', str(OUT / (name + '.json'))], stdout=log, stderr=subprocess.STDOUT, timeout=240)
    d = json.loads((OUT / (name + '.json')).read_text())
    return {'name': name, 'returncode': p.returncode, 'duration_s': d['total_steps']*.033,
            'initialization_s': d['initialization_steps']*.033, 'schedule_complete': d.get('scheduled_budget_correct'),
            'errors': d['simulator_errors'], 'warnings': d['warnings']}


with ThreadPoolExecutor(max_workers=8) as pool:
    results = list(pool.map(run, jobs))
(OUT / 'results.json').write_text(json.dumps(results, indent=2))
print(json.dumps(results, indent=2))
raise SystemExit(0 if all(r['returncode'] == 0 and r['schedule_complete'] and r['duration_s'] <= 600 for r in results) else 1)
