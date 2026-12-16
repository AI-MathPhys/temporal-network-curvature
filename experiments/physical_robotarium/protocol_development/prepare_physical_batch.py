"""Prepare the authorized 40-trial physical batch; performs no submissions."""
import ast
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import random
import shutil

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1] / 'tmp/robotarium-physical-publish/source'
DEST = REPO / 'experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def normalized_ast(text):
    tree = ast.parse(text)
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in {'CONDITION_ORGANIZATION', 'CONDITION_MECHANISM', 'TRIAL_SEED'}:
                node.value = ast.Constant(value=None)
    return ast.dump(tree, include_attributes=False)


def main():
    assert not DEST.exists(), 'Refusing to overwrite an existing physical batch'
    audit = json.loads((ROOT / 'calibration_v1_3/audit_report.json').read_text())
    assert audit['checked_trials'] == 120 and audit['all_cue_budgets_correct'] and audit['all_within_600s']
    frozen = json.loads((ROOT / 'calibration_v1_3/frozen_predictions.json').read_text())
    template = ROOT / 'submit_physical_template.py'
    assert sha(template) == frozen['payload']['script_sha256']
    source = template.read_text()
    rows = json.loads((ROOT / 'calibration_v1_3/holdout_trial_manifest.json').read_text())
    assert len(rows) == 40
    by_key = {(r['seed'], r['organization'], r['mechanism']): r for r in rows}
    (DEST / 'scripts').mkdir(parents=True)
    (DEST / 'simulation_validation/reports').mkdir(parents=True)
    for name in ('calibration_plan.json', 'frozen_predictions.json', 'calibration_report.json',
                 'audit_report.json', 'holdout_trials.csv', 'holdout_trial_manifest.json',
                 'arrival_calibration.png'):
        shutil.copy2(ROOT / 'calibration_v1_3' / name, DEST / 'simulation_validation' / name)
    shutil.copy2(template, DEST / 'template_v1_3.py')
    shutil.copy2(ROOT / 'requirements-validation.txt', DEST / 'simulation_validation/requirements.txt')
    arms = [('persistent', 'single_cue', 'ps'), ('persistent', 'uncertain_evidence', 'pu'),
            ('rotating', 'single_cue', 'rs'), ('rotating', 'uncertain_evidence', 'ru')]
    rng = random.Random(20261210)
    trials = []
    for block, seed in enumerate(range(910001, 910011), 1):
        order = arms.copy()
        rng.shuffle(order)
        for org, mech, code in order:
            validation = by_key[seed, org, mech]
            assert validation['valid'] and validation['scheduled_budget_correct'] and validation['within_portal_duration']
            report_path = ROOT / validation['report']
            assert sha(report_path) == validation['report_sha256']
            shutil.copy2(report_path, DEST / 'simulation_validation/reports' / report_path.name)
            name = f'tnc_v13_{code}_{seed}'
            text = source.replace('CONDITION_ORGANIZATION = "rotating"', f'CONDITION_ORGANIZATION = "{org}"')
            text = text.replace('CONDITION_MECHANISM = "single_cue"', f'CONDITION_MECHANISM = "{mech}"')
            text = text.replace('TRIAL_SEED = 20261211', f'TRIAL_SEED = {seed}')
            assert normalized_ast(text) == normalized_ast(source)
            compile(text, name + '.py', 'exec')
            script = DEST / 'scripts' / (name + '.py')
            script.write_text(text, encoding='utf-8', newline='\n')
            trials.append({'submission_order': len(trials)+1, 'paired_block': block, 'seed': seed,
                           'organization': org, 'mechanism': mech, 'run_id': name,
                           'title': f'TNC v1.3 {code.upper()} seed {seed}', 'script': 'scripts/'+script.name,
                           'script_sha256': sha(script), 'validated_simulator_report_sha256': sha(report_path),
                           'number_of_robots': 8, 'estimated_duration_seconds': 600,
                           'status': 'prepared', 'portal_experiment_id': None, 'portal_url': None,
                           'submitted_utc': None, 'completed_utc': None, 'returned_files': []})
    plan = {'created_utc': datetime.now(timezone.utc).isoformat(), 'protocol': '1.3-pilot',
            'template_sha256': sha(template), 'number_of_trials': 40, 'paired_seed_blocks': 10,
            'source_simulator_commit': '2b1b6136a242c164e53081b794ebf10d904cbaae',
            'authorization': 'User explicitly requested submission of relevant experiments and publication of results to AI-MathPhys/temporal-network-curvature.',
            'scope': 'The four validated Robotarium conditions, ten seeds each; a paired simulator-to-hardware transfer benchmark.',
            'seed_selection': 'All ten locally validated holdout seeds 910001-910010, without outcome-based selection.',
            'order': 'Ascending seed blocks; within-block order shuffled with Python Random seed 20261210 before submission.',
            'batch_gate': 'First seed block checks execution and file retrieval before the remaining nine blocks; retain rejected and failed attempts, and stop for protocol changes if needed.',
            'primary_endpoint': 'Fraction of the six initially uninformed robots arriving by the navigation deadline.',
            'analysis': 'Paired seed-block contrasts and 10,000 bootstrap resamples; keep zeros and failures visible; do not pool simulation with physical data.',
            'frozen_calibration_predictions': frozen['payload']['calibration'],
            'result_policy': 'Archive returned measurement files and logs unmodified; checksum every file; retain provenance and all failures. No credentials or authenticated download URLs in the public folder.',
            'trials': trials}
    raw = json.dumps(plan, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    envelope = {'payload_sha256': hashlib.sha256(raw).hexdigest(), 'payload': plan}
    (DEST / 'physical_plan.json').write_text(json.dumps(envelope, indent=2), encoding='utf-8')
    (DEST / 'submission_manifest.json').write_text(json.dumps(trials, indent=2), encoding='utf-8')
    (DEST / 'README.md').write_text(
        '# Robotarium physical batch: protocol 1.3\n\n'
        '40 prepared trials: four conditions by ten paired seeds. Physical results are pending.\n'
        'This folder distinguishes local simulation evidence from returned hardware measurements.\n\n'
        '- `physical_plan.json`: immutable plan and predictions frozen before physical submission.\n'
        '- `submission_manifest.json`: live submission IDs, statuses and returned-file inventory.\n'
        '- `scripts/`: one standalone Python entry point per trial, differing only in condition and seed.\n'
        '- `simulation_validation/`: **simulation only**; not physical measurements.\n'
        '- `returned/`: created as hardware outputs become available.\n\n'
        'Both organizations have 12 scheduled virtual cue opportunities under identical planned motion.\n'
        'Persistent allocation is six opportunities each to two receivers; rotating is two each to six.\n'
        'This is a controlled virtual-information benchmark, not onboard radio communication.\n'
        'Trials use eight robots, full initialization, official safety barriers and an explicit stop.\n'
        'The portal estimate is 600 seconds per trial.\n', encoding='utf-8')
    print(json.dumps({'folder': str(DEST), 'prepared_trials': len(trials), 'first_batch': trials[:4]}, indent=2))


if __name__ == '__main__':
    main()
