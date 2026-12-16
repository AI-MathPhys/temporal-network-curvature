"""Secondary descriptive diagnostics. These do not select schedules or trials."""
from cal2 import root, read, ctl, csv, mean, csvout
from collections import defaultdict

def analyse():
    with (root/'results.csv').open() as f:
        rows=list(csv.DictReader(f))
    elig={x['rep'] for x in csv.DictReader((root/'pairs_passed.csv').open())}
    out=[]
    pubs=[]
    for row in rows:
        if row['group']!='compare':continue
        bypub=defaultdict(int)
        bypath=defaultdict(lambda: [0,0,0,0])
        dest=root/row['run']
        for slot,node in ctl.records(dest):
            for e in node['events'] or []:
                same=e['Pub']%2==slot
                section=bypath['local' if same else 'wan']
                if e['Kind']=='delivery':
                    dt=e['At']-e['Sent']
                    error=0 if same else 8000000
                    section[0]+=dt<=140000000
                    section[1]+=dt+error<=140000000
                    section[2]+=dt-error<=140000000
                    bypub[e['Pub']]+=int(dt<=140000000)
                elif e['Kind']=='reject':
                    section[3]+=1
        assert sum(bypub.values())==round(float(row['reach'])*248)
        assert sum(v[3] for v in bypath.values())==int(row['rejected'])
        for typ,(n,lower,upper,rejected) in bypath.items():
            den=800*(15 if typ=='local' else 16)
            out.append(dict(rep=row['rep'],arm=row['arm'],eligible=row['rep'] in elig,path=typ,den=den,
                            reach=n*100/den,low=lower*100/den,high=upper*100/den,rejections=rejected))
        for i in range(16):
            pubs.append(dict(rep=row['rep'],arm=row['arm'],eligible=row['rep'] in elig,publisher=i,reach=bypub[i]*100/1550))
    csvout('path.csv',out)
    csvout('publishers.csv',pubs)
    for arm in ('staggered','curvature_guided'):
        sel=[r for r in rows if r['group']=='compare' and r['rep'] in elig and r['arm']==arm]
        print(arm, {k:round(mean(float(r[k]) for r in sel),5) for k in ('reach','low','high','delivery','accepted','rejected')})
        for typ in ('local','wan'):
            print(typ,{k:round(mean(r[k] for r in out if r['arm']==arm and r['eligible'] and r['path']==typ),4) for k in ('reach','low','high','rejections')})
        means=[mean(r['reach'] for r in pubs if r['eligible'] and r['arm']==arm and r['publisher']==i) for i in range(16)]
        print('publisher means', [round(m,2) for m in means])
    for k in ('clock','sfo_p95','nyc_p95'):
        print(k,min(float(x[k]) for x in rows),max(float(x[k]) for x in rows))
    print('Excluded', [x['run'] for x in rows if x['passed']!='True'])
    print('Total published',sum(int(x['published']) for x in rows),'drops',sum(int(x['drops']) for x in rows))
if __name__=="__main__":analyse()
