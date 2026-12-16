"""Assemble existing evidence for publication; never runs or submits a trial."""
import ast
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent
DEST = ROOT.parents[1] / 'tmp/robotarium-physical-publish/source/experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3'
DEST = Path('\\\\?\\' + str(DEST.resolve()))
SIM = DEST / 'simulation_validation'
(DEST / '.gitattributes').write_text('# Preserve frozen artifact bytes and SHA-256 checksums.\n* -text\n', encoding='utf-8', newline='\n')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def dump(p, obj):
    p.write_text(json.dumps(obj, indent=2, allow_nan=False) + '\n', encoding='utf-8', newline='\n')

notice = "Your account is still under review. You'll be able to submit experiments once an administrator approves it."
manifest = json.loads((DEST / 'submission_manifest.json').read_text())
for row in manifest:
    first = row['submission_order'] == 1
    row.update(status='blocked_account_approval' if first else 'prepared_awaiting_account_approval',
               submission_attempted=first, file_uploaded_to_form=first,
               submission_blocker=notice if first else 'Account administrator approval pending')
dump(DEST / 'submission_manifest.json', manifest)
dump(DEST / 'physical_status.json', {
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'timestamp_note': 'Time this status record was written, not the exact submission-attempt time.',
    'status': 'awaiting_account_administrator_approval',
    'prepared_trials': 40, 'submission_attempts': 1, 'accepted_submissions': 0,
    'physical_trials_started': 0, 'physical_trials_completed': 0,
    'first_attempt_run_id': manifest[0]['run_id'],
    'portal_notice': notice, 'portal': 'https://www.robotarium.gatech.edu/experiment',
    'measurement_return_tested': False,
    'publication_authorization': 'User requested publication of the prepared batch and simulator results while physical execution is blocked.'
})

for name in ('calibration_trials.csv', 'calibration_trial_manifest.json', 'trace_manifest.json'):
    shutil.copy2(ROOT / 'calibration_v1_3' / name, SIM / name)
for stage in ('calibration', 'holdout'):
    for source in (ROOT / 'calibration_v1_3' / stage).rglob('*'):
        if source.is_file() and source.suffix != '.npz':
            target = SIM / stage / source.relative_to(ROOT / 'calibration_v1_3' / stage)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
source_dir = SIM / 'validation_source'
source_dir.mkdir(exist_ok=True)
for name in ('submit_physical_template.py', 'check_submission_v1_3.py', 'calibrate_v1_3.py',
             'audit_v1_3.py', 'test_submission.py', 'requirements-validation.txt'):
    shutil.copy2(ROOT / name, source_dir / name)
engineering = SIM / 'engineering_checks'
engineering.mkdir(exist_ok=True)
for name in ('initialization_stress.json', 'unit_tests_clearance.log'):
    shutil.copy2(ROOT / 'development_v1_3' / name, engineering / name)

(DEST / 'README.md').write_text('''# Robotarium prepared batch — protocol 1.3

**Physical execution pending: 40 trials prepared; 0 accepted, started, or completed.**
The first submission attempt was rejected because the account is awaiting administrator approval:

> Your account is still under review. You'll be able to submit experiments once an administrator approves it.

The script was uploaded to the form, but no experiment ID or queue entry was created.
All numerical results in this folder are from the **local simulator**, not physical robots.
The folder date is December 10, 2026 (America/Los_Angeles); UTC records can be December 11.

## Files and provenance

- `physical_plan.json`: immutable plan and predictions frozen before the submission attempt. Its trial statuses describe preparation at freeze time.
- `physical_status.json` and `submission_manifest.json`: current account blocker, attempt status, trial IDs, and returned-file inventory.
- `scripts/`: 40 standalone entries, four conditions × ten paired seeds (910001–910010). Only organization, mechanism, and seed differ from `template_v1_3.py`.
- `simulation_validation/`: completed calibration and holdout evidence, described below.
- `publication_checksums.json`: SHA-256 inventory of published files (excluding itself).

No physical measurement files are available. A `returned/` directory will be added when hardware outputs are actually retrieved, preserving original files with hashes and trial provenance.

## Simulator results

All 80 calibration trials and 40 held-out trials passed the recorded simulator checks.
The simulator was pinned to commit `2b1b6136a242c164e53081b794ebf10d904cbaae`.
Mean fraction of the six initially uninformed robots arriving before the deadline:

| Organization / mechanism | Calibration (20 seeds) | Holdout (10 seeds) |
| --- | ---: | ---: |
| Persistent / single cue | 0.2333 | 0.2333 |
| Rotating / single cue | 0.4833 | 0.5333 |
| Persistent / uncertain evidence | 0.2333 | 0.2500 |
| Rotating / uncertain evidence | 0.0000 | 0.0000 |

Held-out rotating-minus-persistent contrasts were +0.30 for single cue (95% paired-seed bootstrap interval [0.20, 0.40]) and −0.25 for uncertain evidence ([−0.30, −0.20]). The interaction was +0.55 ([0.4667, 0.65]). These are simulator estimates from ten paired seeds, not independent robot observations.
The zero response under rotating uncertain evidence follows from the designed two observations per recipient versus the three-observation threshold; it is not a new physical finding.

The audit checked 120 summary/stdout round trips, 30 matched four-condition seed blocks, 90 identical information-phase trajectory comparisons, and 4,320 proximity dwells. Maximum total simulated duration was 418.572 s, minimum robot-centre separation 0.24089 m, and maximum wheel-rim speed 0.19 m/s. These checks do not guarantee hardware performance.

## Physical protocol and remaining gate

Trials use eight robots, full initialization, official safety barriers, an explicit stop, and a 600-second portal estimate. Both organizations have 12 scheduled virtual cue opportunities under identical planned motion: six each to two recipients for persistent, and two each to six recipients for rotating. This tests controlled virtual information, not onboard radio communication.

After account approval, the frozen plan calls for the first four-condition seed block to establish physical execution and measurement retrieval before submitting the remaining 36 trials. Physical transfer of the JSON/NPZ exports remains untested. Retain failures and zeros, and never pool physical measurements with simulator results.
''', encoding='utf-8', newline='\n')
(SIM / 'README.md').write_text('''# Local simulator evidence only

This archive contains both stage CSV tables, frozen calibration plan and predictions, aggregate report, audit report, all 120 per-run JSON reports and stdout logs, and all 120 exported summary JSON files. `reports/` repeats the 40 held-out reports referenced by the physical batch. The figure is `arrival_calibration.png`.

The 120 raw NPZ trajectories total about 312 MiB and are retained locally, not included in this Git folder. Their original SHA-256 hashes are in `trace_manifest.json`. The recorded trajectory audit was performed against those files; reproducing that audit requires the trajectories or fresh simulator runs. This is therefore a summary/report archive, not a complete raw-trajectory archive.

Original report paths use the Windows-relative prefix `calibration_v1_3\\`; within this archive, remove that prefix and normalize backslashes to slashes to locate the corresponding report. Original files and hashes have not been rewritten. Source code is preserved byte-for-byte under `validation_source/`.

To reproduce fresh simulator runs on Windows with Python 3.12.10, copy `validation_source/` into a new scratch directory, install `requirements-validation.txt`, and run `python calibrate_v1_3.py`, followed by `python audit_v1_3.py`. The calibration runner writes a new `calibration_v1_3/` directory and refuses to overwrite frozen artifacts. `python -m pytest test_submission.py` runs the regression checks. These commands run only the local simulator; they do not submit to Robotarium. Fresh wall times, timestamps and regenerated report hashes will differ.

`engineering_checks/` records the prior initialization stress check and regression-test result. The historical simulator manifests and reports are evidence of completed local work, not physical submission status; see `../physical_status.json` for that status.
''', encoding='utf-8', newline='\n')

def norm(text):
    tree = ast.parse(text)
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in {'CONDITION_ORGANIZATION', 'CONDITION_MECHANISM', 'TRIAL_SEED'}:
                node.value = ast.Constant(None)
    return ast.dump(tree, include_attributes=False)

template = DEST / 'template_v1_3.py'
for row in manifest:
    script = DEST / row['script']
    assert sha(script) == row['script_sha256']
    assert norm(script.read_text()) == norm(template.read_text())
    compile(script.read_text(), script.name, 'exec')
    assert row['portal_experiment_id'] is None and row['submitted_utc'] is None
for path in (DEST / 'physical_plan.json', SIM / 'calibration_plan.json', SIM / 'frozen_predictions.json'):
    envelope = json.loads(path.read_text())
    raw = json.dumps(envelope['payload'], sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    assert hashlib.sha256(raw).hexdigest() == envelope['payload_sha256']
for stage in ('calibration', 'holdout'):
    rows = json.loads((SIM / f'{stage}_trial_manifest.json').read_text())
    for row in rows:
        report = SIM / Path(row['report']).relative_to('calibration_v1_3')
        assert sha(report) == row['report_sha256']
        assert row['valid']
plan = json.loads((SIM / 'calibration_plan.json').read_text())['payload']
for name, key in [('submit_physical_template.py', 'submission_sha256'), ('check_submission_v1_3.py', 'validator_sha256'), ('calibrate_v1_3.py', 'calibration_runner_sha256')]:
    assert sha(source_dir / name) == plan[key]
files = sorted(p for p in DEST.rglob('*') if p.is_file() and p.name != 'publication_checksums.json')
dump(DEST / 'publication_checksums.json', {p.relative_to(DEST).as_posix(): sha(p) for p in files})
print(json.dumps({'prepared_scripts_verified': len(manifest), 'simulator_reports_verified': 120,
                  'published_files': len(files) + 1, 'total_bytes': sum(p.stat().st_size for p in files),
                  'physical_accepted': 0}))
