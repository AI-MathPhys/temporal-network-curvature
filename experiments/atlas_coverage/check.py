"""Re-run three reference contrasts on actual data and verify the corrected rank selection."""
from score import *
opt=args()
w=opt.work
jobs=inventory(opt.store,opt.arrays)
tested=set()
for j in sorted(jobs,key=lambda x:x[2]):
    key,path,n,known=j
    rows=json.loads(output_for(w,key).read_text())
    r=rows[1]
    if key=='rescan:global-fishing-watch-events':
        data=events(path)
        assert scan(data)==[{k:v for k,v in x.items() if k!=ID} for x in rows]
        prep=prepare(data)
        diffs=np.concatenate([evaluate(data,prep,x) for x in rows[2:] if x['eligible']])
        file=w/'scores'/(output_for(w,key).stem+'.csv')
        assert abs(pd.read_csv(file)['mean'].iloc[0]-diffs.mean())<1.e-10
        print(key,'corrected prefix matched',len(data[0]),len(diffs))
    if r['eligible']<50 or r['eligible']>5000 or n>150000 or r['train']!=int(.6*r['n']) or r['start']!=int(.8*r['n']):continue
    kind=cohort().loc[key,'native_representation']
    cat=(kind,known)
    if cat in tested:continue
    data=events(path)
    t,keys,groups,_,_,_=data
    diff=evaluate(data,prepare(data),r)
    z=ref.score_dataset_group_propensity(dict(dataset_id=key,status='loaded',times=t,groups=[tuple(groups[i]) for i in keys]),20000)
    error=abs(diff.mean()-z['degk_tb_mean'])
    assert error<1e-10 and z['timestamps_scored']==len(diff) and z['events_scored']==r['eligible']
    print(key,cat,len(diff),'absolute error',error)
    tested.add(cat)
assert len(tested)>=3
