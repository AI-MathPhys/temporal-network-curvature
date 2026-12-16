import pathlib, json, hashlib, math, ast, shutil, struct, re, datetime as dt
P=pathlib.Path
b=P('\\\\?\\'+str(P('tmp/robotarium-physical-publish/source/experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3').resolve()))
ev=P('output/robotarium_submission')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.loads(f.read_text(encoding='utf8'))
def write(f,x):f.write_text(json.dumps(x,indent=2,allow_nan=False)+'\n',encoding='utf8',newline='\n')
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
rows=read(b/'submission_manifest.json')
plan=read(b/'physical_plan.json')
def verify():
 for n,h in read(b/'publication_checksums.json').items():assert sha(b/n)==h,n
 payload=plan['payload']
 assert hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()==plan['payload_sha256']
 assert len(rows)==40 and len(set(r['title'] for r in rows))==40
 for r,z in zip(rows,payload['trials'],strict=True):
    for k in ['script','script_sha256','title','submission_order','organization','mechanism','seed','validated_simulator_report_sha256','number_of_robots','estimated_duration_seconds']:assert r[k]==z[k]
    assert sha(b/r['script'])==r['script_sha256']
    assert sha(b/'simulation_validation/reports'/(r['organization']+'_'+r['mechanism']+'_'+str(r['seed'])+'.json'))==r['validated_simulator_report_sha256']
    tree=ast.parse((b/r['script']).read_text())
    vals={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['CONDITION_ORGANIZATION','CONDITION_MECHANISM','TRIAL_SEED','N_ROBOTS']}
    assert list(vals.values())==[r['organization'],r['mechanism'],r['seed'],8]
 print('Verified frozen plan, publication inventory, all 40 scripts and simulator records')
def duration(f):
 d=f.read_bytes()
 assert d[4:8]==b'ftyp' and b'mdat' in d and b'moov' in d
 a=d.index(b'mvhd')+4
 clock,ticks=struct.unpack_from('>II',d,a+12) if not d[a] else struct.unpack_from('>IQ',d,a+20)
 return ticks/clock
def assess(i,r):
 suffix=f' ({i})' if i else ''
 log=P.home()/'Downloads'/('log'+suffix+'.txt')
 video=P.home()/'Downloads'/('robotarium_video'+suffix+'.mp4')
 text=log.read_text()
 assert 'Initializing 8 robots' in text and 'At initial conditions... Starting Experiment' in text
 assert not re.search('Traceback|Exception|https?://|token=|@|password|collision|violation',text,re.I)
 s=json.loads(text.splitlines()[-1])
 assert [s[k] for k in ['organization','mechanism','seed']]==[r[k] for k in ['organization','mechanism','seed']]
 assert s['schedule_complete'] and s['n_robots']==8 and len(s['exchanges'])==s['n_beacon_encounters']==12 and s['tour_completion_s']<s['information_duration_s']
 assert len(s['tour_contacts'])==36 and len(s['pairings'])==6
 assert len({(e['epoch'],e['stage'],e['i']) for e in s['tour_contacts']})==36
 assert sorted((e['epoch'],e['sender'],e['receiver']) for e in s['exchanges'])==sorted((epoch,x,y) for epoch,pairs in enumerate(s['pairings']) for x,y in pairs)
 assert all(e['distance_m']<=.46 and e['time_s']-e['start_s']>=.30-1e-9 for e in s['tour_contacts']+s['exchanges'])
 counts=[sum(e['receiver']==j for e in s['exchanges']) for j in range(8)]
 assert counts==s['per_robot_encounters'] and sorted(counts[2:])==([0]*4+[6]*2 if r['organization']=='persistent' else [2]*6)
 confident=[True,True]+[False]*6
 for e in s['exchanges']:confident[e['receiver']]=e['confident']
 arrivals=[]
 for j in range(8):
    theta=math.pi*j/4
    err=math.hypot(s['final_poses'][0][j]-.95-.34*math.cos(theta),s['final_poses'][1][j]-.34*math.sin(theta))
    assert abs(err-s['per_robot_error_m'][j])<1e-8
    arrivals.append(confident[j] and err<=.28)
 assert arrivals==s['per_robot_arrived'] and sum(arrivals[2:])/6==s['uninformed_arrival_fraction'] and sum(confident[2:])/6==s['uninformed_confident_fraction']
 assert [v is not None for v in s['first_arrival_times_s'][2:]]==arrivals[2:]
 dur=duration(video)
 assert 360<dur<600
 rec=dict(run_id=r['run_id'],experiment_id=r['portal_experiment_id'],portal_url=r['portal_url'],status='completed',completed_utc='2026-12-14T'+['13:14:52','13:23:38','13:32:24','14:02:00'][i]+'Z',retrieved_utc=now(),video_duration_s=dur,log_summary=True,separate_data_files=[],return_messages=[],schedule_complete=True,tour_completion_s=s['tour_completion_s'],contacts=36,exchanges=12,arrived=sum(arrivals[2:]),confident=sum(confident[2:]),uninformed=6,returned_files=[])
 for f,name in [(log,'log.txt'),(video,'robotarium_video.mp4')]:
    dest=b/'returned'/r['run_id']/name
    dest.parent.mkdir(exist_ok=True,parents=True)
    if not dest.exists():shutil.copyfile(f,dest)
    assert sha(f)==sha(dest)
    rec['returned_files'].append(dict(path=dest.relative_to(b).as_posix(),sha256=sha(f),bytes=f.stat().st_size))
 print(r['title'],dur,rec['arrived'],rec['confident'])
 return rec
if __name__=='__main__':
 verify()
 a=[assess(i,r) for i,r in enumerate(rows[:4])]
 assert len({f['sha256'] for r in a for f in r['returned_files']})==8
 write(ev/'physical_910001.json',a)
