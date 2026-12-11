"""Local-only calibration, prediction freeze, then independent simulator validation.

No network access or Robotarium portal calls. Keep failed/zero-response trials.
Run using the pinned validation environment: python calibrate.py
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import csv
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys
import numpy as np

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'calibration_v1_3'
SCRIPT = ROOT / 'submit_physical_template.py'
ARMS = [(o, m) for o in ('persistent', 'rotating')
        for m in ('single_cue', 'uncertain_evidence')]
CALIBRATION_SEEDS = list(range(810001, 810021))
HOLDOUT_SEEDS = list(range(910001, 910011))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def freeze(path, payload):
    if path.exists():
        raise FileExistsError(f'Refusing to overwrite frozen artifact: {path}')
    raw = json.dumps(payload, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    envelope = {'frozen_utc': datetime.now(timezone.utc).isoformat(),
                'payload_sha256': hashlib.sha256(raw).hexdigest(), 'payload': payload}
    path.write_text(json.dumps(envelope, indent=2, allow_nan=False), encoding='utf-8')
    return envelope


def trial(stage, organization, mechanism, seed):
    name = f'{organization}_{mechanism}_{seed}'
    folder = OUT / stage
    folder.mkdir(exist_ok=True)
    report = folder / (name + '.json')
    with (folder / (name + '.log')).open('w', encoding='utf-8') as log:
        try:
            completed = subprocess.run(
                [sys.executable, str(ROOT / 'check_submission_v1_3.py'), '--script', str(SCRIPT),
                 '--organization', organization, '--mechanism', mechanism,
                 '--seed', str(seed), '--report', str(report)],
                stdout=log, stderr=subprocess.STDOUT, timeout=300)
            code = completed.returncode
        except subprocess.TimeoutExpired:
            code = -1
    data = json.loads(report.read_text()) if report.exists() else {}
    result = data.get('result') or {}
    valid = (code == 0 and bool(data.get('final_velocity_zero'))
             and not data.get('simulator_errors') and not data.get('warnings')
             and data.get('trace_checks', {}).get('finite', False))
    row = {
        'stage': stage, 'organization': organization, 'mechanism': mechanism, 'seed': seed,
        'valid': valid, 'returncode': code, 'exception': data.get('exception'),
        'arrival_fraction': result.get('uninformed_arrival_fraction'),
        'confident_fraction': result.get('uninformed_confident_fraction'),
        'beacon_encounters': result.get('n_beacon_encounters'),
        'raw_beacon_proximity_episodes': data.get('raw_beacon_proximity_episodes'),
        'scheduled_budget_correct': data.get('scheduled_budget_correct', False),
        'within_portal_duration': data.get('within_portal_duration', False),
        'initialization_duration_s': data.get('initialization_steps', 0) * .033 if data.get('initialization_steps') else None,
        'distinct_recipients': sum(c > 0 for c in result.get('per_robot_encounters', [])[2:]),
        'mean_information_travel_m': float(np.mean(result['travel_information_m'])) if result else None,
        'mean_navigation_travel_m': float(np.mean(result['travel_navigation_m'])) if result else None,
        'total_duration_s': data.get('total_steps', 0) * .033 if data.get('total_steps') else None,
        'report': str(report.relative_to(ROOT)), 'report_sha256': digest(report) if report.exists() else None,
    }
    return row


def run_stage(stage, seeds):
    jobs = [(stage, o, m, s) for s in seeds for o, m in ARMS]
    rows = []
    with ThreadPoolExecutor(max_workers=8) as pool:
        for future in as_completed([pool.submit(trial, *j) for j in jobs]):
            row = future.result()
            rows.append(row)
            if len(rows) % 8 == 0 or not row['valid']:
                print(f"{stage}: {len(rows)}/{len(jobs)} completed; invalid={sum(not r['valid'] for r in rows)}", flush=True)
    rows.sort(key=lambda r: (r['seed'], r['organization'], r['mechanism']))
    with (OUT / f'{stage}_trials.csv').open('w', newline='', encoding='utf-8') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (OUT / f'{stage}_trial_manifest.json').write_text(json.dumps(rows, indent=2), encoding='utf-8')
    return rows


def estimate(values):
    values = np.asarray(values, dtype=float)
    if not len(values):
        return None
    rng = np.random.default_rng(92017)
    samples = values[rng.integers(0, len(values), size=(10000, len(values)))].mean(axis=1)
    return {'n_independent_seeds': len(values), 'mean': float(values.mean()),
            'sd': float(values.std(ddof=1)) if len(values) > 1 else 0.0,
            'bootstrap_95_ci': np.quantile(samples, [.025, .975]).tolist()}


def analyze(rows):
    # Do not use survivor-only analyses if a condition failed for a paired seed.
    seeds = sorted({r['seed'] for r in rows})
    valid_seeds = [s for s in seeds if sum(r['valid'] for r in rows if r['seed'] == s) == 4]
    by_key = {(r['seed'], r['organization'], r['mechanism']): r for r in rows}
    stats = {}
    for org, mechanism in ARMS:
        arm = [by_key[s, org, mechanism] for s in valid_seeds]
        stats[f'{org}__{mechanism}'] = {
            field: estimate([r[field] for r in arm]) for field in
            ('arrival_fraction', 'confident_fraction', 'beacon_encounters', 'raw_beacon_proximity_episodes',
             'distinct_recipients', 'mean_information_travel_m', 'mean_navigation_travel_m')}
    contrasts = {}
    diffs = {}
    for mechanism in ('single_cue', 'uncertain_evidence'):
        values = [by_key[s, 'rotating', mechanism]['arrival_fraction']
                  - by_key[s, 'persistent', mechanism]['arrival_fraction'] for s in valid_seeds]
        diffs[mechanism] = np.asarray(values)
        contrasts[f'rotating_minus_persistent__{mechanism}'] = estimate(values)
    contrasts['interaction_single_cue_minus_uncertain_evidence'] = estimate(diffs['single_cue'] - diffs['uncertain_evidence'])
    return {'attempted_trials': len(rows), 'invalid_trials': sum(not r['valid'] for r in rows),
            'complete_paired_seeds': valid_seeds, 'excluded_seeds': sorted(set(seeds) - set(valid_seeds)),
            'arms': stats, 'paired_contrasts': contrasts}


def main():
    OUT.mkdir(exist_ok=True)
    plan = {
        'protocol': '1.3-pilot', 'execution': 'local official simulator only',
        'submission_sha256': digest(SCRIPT), 'validator_sha256': digest(ROOT / 'check_submission_v1_3.py'),
        'calibration_runner_sha256': digest(Path(__file__)),
        'simulator_commit': '2b1b6136a242c164e53081b794ebf10d904cbaae',
        'versions': {x: importlib.metadata.version(x) for x in ('numpy', 'matplotlib', 'cvxopt', 'robotarium_python_simulator')},
        'calibration_seeds': CALIBRATION_SEEDS, 'holdout_seeds': HOLDOUT_SEEDS,
        'conditions': ARMS, 'primary_endpoint': 'fraction of initially uninformed robots arriving by navigation deadline',
        'unit_of_replication': 'seed, paired across the four arms',
        'analysis': '10,000 paired-seed bootstrap resamples; no independence assumption across robots',
        'failure_rule': 'retain all attempted trials; exclude incomplete seed blocks from paired estimates and list them',
        'zero_encounter_rule': 'zero encounters and zero arrivals are retained as valid outcomes',
        'tuning': 'none; controller and schedule remain unchanged',
        'engineering_phase': 'Separate development trials and 32 initialization stress seeds preceded this freeze; calibration and holdout seeds are new.',
        'schedule': 'Six feedback-paced tours within a fixed 300-second information phase; every visit requires both beacons to reach their waypoint and dwell close to the visited recipients. All motion/advancement is independent of organization or information state. One selected virtual cue per beacon per tour. Persistent counts [6,6,0,0,0,0]; rotating [2,2,2,2,2,2].',
        'readiness_rule': 'All trials must have zero diagnostic errors, 12 scheduled cues with the prescribed allocation, and total simulated duration <=600 seconds. Readiness failures are retained in estimates and listed separately.',
        'matching_rule': 'The entire information-phase pose/control traces and per-robot travel must be identical across all four arms for each seed.',
        'estimand': 'Effect of allocating a fixed budget of software-generated virtual cues under matched physical motion; not spontaneous contact formation or radio propagation.',
        'heldout_protocol': 'freeze calibration estimates before launching any holdout job',
        'limits': 'Simulation calibration is not proof of transport to physical robots; no desired sign is imposed.'
    }
    freeze(OUT / 'calibration_plan.json', plan)
    calibration = run_stage('calibration', CALIBRATION_SEEDS)
    assert digest(SCRIPT) == plan['submission_sha256']
    cal_stats = analyze(calibration)
    predictions = freeze(OUT / 'frozen_predictions.json', {
        'plan_sha256': digest(OUT / 'calibration_plan.json'),
        'script_sha256': digest(SCRIPT), 'calibration_data_sha256': digest(OUT / 'calibration_trials.csv'),
        'calibration': cal_stats,
        'interpretation': 'Empirical simulation means and uncertainty; physical transfer remains unvalidated.',
        'holdout_seeds': HOLDOUT_SEEDS})
    print('Calibration predictions frozen; starting independent simulator holdout.', flush=True)
    heldout = run_stage('holdout', HOLDOUT_SEEDS)
    assert digest(SCRIPT) == plan['submission_sha256']
    hold_stats = analyze(heldout)
    comparison = {}
    for arm in cal_stats['arms']:
        pred = cal_stats['arms'][arm]['arrival_fraction']
        obs = hold_stats['arms'][arm]['arrival_fraction']
        comparison[arm] = {'predicted_arrival_fraction': pred['mean'] if pred else None,
                           'heldout_arrival_fraction': obs['mean'] if obs else None,
                           'absolute_error': abs(pred['mean'] - obs['mean']) if pred and obs else None}
    result = {'calibration': cal_stats, 'holdout': hold_stats,
              'holdout_prediction_errors': comparison,
              'frozen_predictions_sha256': predictions['payload_sha256'],
              'maximum_duration_s': max(r['total_duration_s'] or 0 for r in calibration + heldout),
              'any_trial_exceeds_portal_limit_600s': any((r['total_duration_s'] or 0) > 600 for r in calibration + heldout),
              'readiness_failures': [r for r in calibration + heldout if not (r['valid'] and r['scheduled_budget_correct'] and r['within_portal_duration'])]}
    (OUT / 'calibration_report.json').write_text(json.dumps(result, indent=2, allow_nan=False), encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
