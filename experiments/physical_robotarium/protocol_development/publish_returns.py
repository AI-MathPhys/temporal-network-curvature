from archive_910001 import *
verify()
ret=read(ev/'physical_910001.json')
for r,h in zip(rows[:4],ret,strict=True):
    assert r['run_id']==h['run_id'] and r['portal_experiment_id']==h['experiment_id']
    r.update(status='completed',completed_utc=h['completed_utc'],returned_files=h['returned_files'],last_observed_utc=h['retrieved_utc'],schedule_complete=True,physical_arrivals=h['arrived'],physical_uninformed=6)
    for f in r['returned_files']:assert sha(b/f['path'])==f['sha256']
write(b/'hardware_910001.json',ret)
write(ev/'first_block_receipts.json',rows[:4])
entries=read(ev/'next_receipts.json')
for r in rows[4:]:
    if r['title'] in entries:
        record=entries[r['title']]
        eid,stamp=record
        assert re.fullmatch('[0-9a-f]{24}',eid) and r['portal_experiment_id'] in [None,eid]
        r.update(status='submitted',portal_experiment_id=eid,portal_url='https://www.robotarium.gatech.edu/experiment/'+eid,submission_attempted=True,file_uploaded_to_form=True,submitted_utc=stamp,last_observed_utc=now())
        if stamp is None:
            assert r['title'] in ['TNC v1.3 RS seed 910005','TNC v1.3 PS seed 910005']
            r['portal_created_display']='Dec 14, 26, 09:02 AM'
    else:
        assert not r['portal_experiment_id']
        r['status']='prepared'
ids=[r['portal_experiment_id'] for r in rows if r['portal_experiment_id']]
assert len(ids)==len(set(ids))==4+len(entries)
write(b/'submission_manifest.json',rows)
status=read(b/'physical_status.json')
status.update(recorded_utc=now(),status='first_block_completed_followup_submitted',submission_attempts=len(ids)+1,accepted_submissions=len(ids),remaining_unsubmitted=40-len(ids),physical_trials_completed_observed=4,physical_execution_started_observed=True,measurement_return_tested=True,measurement_channel='JSON summary in stdout and MP4, no separate JSON or NPZ returned',queue_position_observed=74,queue_total_observed=110,next_gate='Inspect returned hardware logs and recordings as each submitted trial finishes.')
write(b/'physical_status.json',status)
readme=(b/'README.md').read_text(encoding='utf8')
intro=f"""# Robotarium hardware study — protocol 1.3

**Four completed hardware trials, {len(entries)} further submissions accepted and {36-len(entries)} unsubmitted.** The [manifest](submission_manifest.json) links each accepted experiment. All counts refer to portal observations.

## Physical results for seed 910001

Each of the four [hardware logs and recordings](returned/) documents an eight-robot run. All four logs report a completed six-tour schedule, 36 tour contacts and 12 selected proximity-gated virtual exchanges. The primary outcome counts initially uninformed robots that were confident and within 0.28 m of their assigned target at the deadline. Final poses and the last confidence state reproduce all four counts. First-arrival records give the same counts here.

| Portal record | Condition | Arrived | Confident | Tour completion, nominal s | Log | Video |
|---|---|---:|---:|---:|---|---|
"""
for r,h in zip(rows,ret):
    path='returned/'+r['run_id']
    intro+=f"| [{r['title']}]({r['portal_url']}) | {r['organization']} / {r['mechanism'].replace('_',' ')} | {h['arrived']}/6 | {h['confident']}/6 | {h['tour_completion_s']:.3f} | [log]({path}/log.txt) | [MP4]({path}/robotarium_video.mp4) |\n"
intro+="""
Rotating minus persistent was +1/6 with single cues and −1/6 with uncertain evidence. Their difference was +2/6. This is one paired seed. It cannot establish a population effect. The zero under rotating uncertain evidence is expected because two observations cannot reach the threshold of three.

The portal supplied log.txt and MP4 for each trial, with no return messages or separate data downloads at retrieval. The logs contain initialization and start records, an unrelated Matplotlib 3D import warning and a complete final JSON line. The scripts printed these summaries after navigation. Timing in the summaries follows controller steps. Video duration includes other activity. Without NPZ traces, continuous safety margins and full path matching cannot be independently reconstructed. The primary outcome is available, so the remaining submissions use the frozen scripts without protocol changes.

See [hardware provenance](hardware_910001.json) for completion times, video durations, checksums and the file inventory. The original rejected attempt remains in [submission history](submission_history.json). The first four submission times in the manifest use portal display strings. Later UTC submission times record the local observation at the submission click.
"""
intro+='\nFor RS and PS at seed 910005, the portal confirmed both experiment IDs after a browser interruption. The manifest preserves the displayed creation minute and leaves the exact click times blank.\n'
readme=intro+'\n'+readme[readme.index('## Files and provenance'):]
readme=readme.replace('No physical measurement files are available. A `returned/` directory will be added when hardware outputs are actually retrieved, preserving original files with hashes and trial provenance.', 'The `returned/` directory stores the unmodified physical logs and recordings grouped by run ID. Simulator output is kept separately.')
readme=readme.split('## Physical protocol and remaining gate')[0].split('## Physical protocol\n')[0]+'## Physical protocol\n\nTrials use eight robots with initialization, barrier certificates and a final stop. Both organizations schedule 12 virtual cue opportunities under the same intended movement. Persistent gives six each to two recipients. Rotating gives two each to six recipients. This tests controlled virtual information, not onboard radio communication.\n'
(b/'README.md').write_text(readme,encoding='utf8',newline='\n')
write(b/'publication_checksums.json',{f.relative_to(b).as_posix():sha(f) for f in sorted(b.rglob('*')) if f.is_file() and f.name!='publication_checksums.json'})
verify()
print(status)

