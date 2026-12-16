"""Record observed portal submissions without changing the frozen plan."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

base = Path('tmp/robotarium-physical-publish/source/experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3').resolve()
base = Path('\\\\?\\' + str(base))
now = datetime.now(timezone.utc).isoformat()
ids = {'ps': '6b1c21ff809a4d4ef6441f90', 'ru': '6b1c22cc809a4d4ef6441f91',
       'pu': '6b1c22e930d01d7762218dba', 'rs': '6b1c270b809a4d4ef6441fe2'}
times = {'ps': 'Dec 11, 26, 08:17 AM', 'ru': 'Dec 11, 26, 08:20 AM',
         'pu': 'Dec 11, 26, 08:20 AM', 'rs': 'Dec 11, 26, 08:38 AM'}
def write(name, obj):
    (base/name).write_text(json.dumps(obj, indent=2)+'\n', encoding='utf-8', newline='\n')
rows = json.loads((base/'submission_manifest.json').read_text())
for row in rows:
    row['submission_blocker'] = None
    if row['seed'] == 910001:
        code = row['run_id'].split('_')[2]
        row.update(status='submitted', submission_attempted=True, file_uploaded_to_form=True,
                   portal_experiment_id=ids[code], portal_url='https://www.robotarium.gatech.edu/experiment/'+ids[code],
                   submitted_portal_display=times[code], last_observed_utc=now)
    else:
        row['status'] = 'prepared_awaiting_first_block_results'
write('submission_manifest.json', rows)
old = json.loads((base/'physical_status.json').read_text())
write('submission_history.json', {'initial_blocked_attempt': old, 'first_block_observation': {
    'observed_utc': now, 'status': 'Submitted', 'experiment_ids': ids, 'queue_position':37,
    'queue_total':42, 'completed_experiments':0,
    'time_note':'Portal date strings preserved without assuming their time zone; observed_utc is the record time.'}})
write('physical_status.json', {'recorded_utc': now, 'status':'first_seed_block_submitted_awaiting_results',
    'account_submission_access_confirmed':True, 'prepared_trials':40, 'submission_attempts':5,
    'accepted_submissions':4, 'remaining_unsubmitted':36, 'physical_trials_completed_observed':0,
    'physical_execution_started_observed':False, 'measurement_return_tested':False,
    'queue_position_observed':37, 'queue_total_observed':42,
    'portal':'https://www.robotarium.gatech.edu/dashboard',
    'next_gate':'Inspect physical execution and returned measurement files for the first four-arm seed block before submitting the remaining 36 trials.'})
readme = (base/'README.md').read_text()
start = readme.index('**Physical execution pending:')
end = readme.index('All numerical results')
readme = readme[:start] + '''**Account approved for submission: the first four trials are accepted and queued; 36 remain unsubmitted.**
All four conditions for seed 910001 showed `Submitted` on December 11, 2026. No completed physical results were available at the recorded observation. The dashboard showed queue position 37 of 42.

| Condition | Accepted experiment |
| --- | --- |
| Persistent / single cue | [PS 910001](https://www.robotarium.gatech.edu/experiment/6b1c21ff809a4d4ef6441f90) |
| Rotating / uncertain evidence | [RU 910001](https://www.robotarium.gatech.edu/experiment/6b1c22cc809a4d4ef6441f91) |
| Persistent / uncertain evidence | [PU 910001](https://www.robotarium.gatech.edu/experiment/6b1c22e930d01d7762218dba) |
| Rotating / single cue | [RS 910001](https://www.robotarium.gatech.edu/experiment/6b1c270b809a4d4ef6441fe2) |

The original account-review rejection is retained in `submission_history.json`; it no longer blocks submission.
''' + readme[end:]
readme = readme.replace('current account blocker, attempt status, trial IDs, and returned-file inventory.', 'current queue status, trial IDs, and returned-file inventory; historical rejection is retained separately.')
readme = readme.replace('After account approval, the frozen plan calls for the first four-condition seed block to establish physical execution and measurement retrieval before submitting the remaining 36 trials.', 'The first four-condition seed block has been submitted. The frozen plan requires checking physical execution and measurement retrieval before submitting the remaining 36 trials.')
(base/'README.md').write_text(readme, encoding='utf-8', newline='\n')
files = sorted(p for p in base.rglob('*') if p.is_file() and p.name != 'publication_checksums.json')
write('publication_checksums.json', {p.relative_to(base).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
Path('output/robotarium_submission/first_block_receipts.json').write_text(json.dumps(rows[:4],indent=2)+'\n', encoding='utf-8')
print('Recorded four accepted experiment IDs; frozen plan and scripts unchanged.')
