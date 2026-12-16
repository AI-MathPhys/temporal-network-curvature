from pathlib import Path
from shared_rule import eligible
from study import read,sha,design,metadata,check,write
import datetime
cfg,rows=design()
root=Path('measurements')
assert metadata(cfg,rows)==read(Path('proposed/design.json'))
assert not (root/rows[6]['run_id']).exists()
assert len(list(root.glob('full*')))==6
assert all(eligible(read(root/r['run_id']/'summary.json')) for r in rows[:6])
amendment={
    'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'before_order':7,'reason':'NYC1 shared CPU contention. Order 6 per-host p95 3.940682 ms. No delivery outcomes examined.',
    'scope':'Shared CPU exploratory analysis of all assigned policies. Retain all measured trials, including trial six. No measured trial reruns. Original metadata, per-trial summaries, worker checks and QC flags preserved.',
    'rule':'Keep preplanned timing gates except per-host publication median and p95, now reported as flags. Retain pooled median <=1ms, pooled p95 <=3ms, drift <=1ms, clock <=8ms, connectivity and integrity gates.',
    'sensitivity':'For each cell also report original-QC subset of complete matched blocks (all seven schedules passing), descriptive only. Training includes all nine designated calibration trials under the amended rule.',
    'original_campaign_sha256':sha(root/'campaign.json'),
    'first_six':{r['run_id']:sha(root/r['run_id']/'checksums.json') for r in rows[:6]},
    'code':{x:sha(Path(x)) for x in ('shared_rule.py','shared_study.py','shared_guarded.py','shared_campaign.py','guard.py')}}
write(root/'amendment.json',amendment)
print('Amendment SHA256',sha(root/'amendment.json'))
