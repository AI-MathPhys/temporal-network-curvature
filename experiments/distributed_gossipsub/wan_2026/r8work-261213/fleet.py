from pathlib import Path
import time, subprocess,json,sys,ipaddress,itertools,os
from workers import private,prefix,inventory,REGIONS,parallel
from guard import start_file,status
from core.design import write
sku='s-4vcpu-8gb-240gb-intel'
names=[f'{prefix}-{i}-{site}' for i,site in enumerate(REGIONS)]
link_names={f'{prefix}-{a}-{b}':(a,b) for a,b in itertools.combinations(REGIONS[:4],2)}
doctl=str(Path('cli/doctl.exe').resolve())
keyid=61576328
def api(*parts,mutate=False):
    cmd=[doctl,'--config',str(private/'do.yaml'),'--context',prefix,'--http-retry-max','0','-o','json',*map(str,parts)]
    res=subprocess.run(cmd,capture_output=True,timeout=60)
    if res.returncode:raise RuntimeError(str(parts[:3])+' '+(res.stderr or res.stdout).decode(errors='replace')[:500])
    return json.loads(res.stdout or b'[]') if not mutate else None
def owned():
    rows=api('compute','droplet','list')
    live={}
    for h in rows or []:
        if h['name'] not in names: continue
        i=names.index(h['name'])
        assert h['region']['slug']==REGIONS[i] and h['size_slug']==sku
        assert i not in live
        stamp=private/f'slot-{i}.id'
        if not stamp.exists():
            assert (private/f'create-{i}').exists()
            stamp.write_text(str(h['id']))
        assert stamp.read_text()==str(h['id'])
        live[i]=h
    return live
def ready():
    keys=api('compute','ssh-key','list')
    assert any(x["name"]==prefix and x["id"]==keyid and x["fingerprint"]=="a3:9c:10:5b:ae:95:6f:87:14:af:51:fd:01:56:02:ef" for x in keys)
    assert not api('compute','droplet','list') and not api('vpcs','peerings','list')
    size,=[s for s in api('compute','size','list') if s['slug']==sku]
    assert size['available'] and size['price_hourly']<=.09524 and set(REGIONS)<=set(size['regions'])
    print("Confirmed SKU, regions, empty fleet and key ID",keyid,flush=True)
def orders():
    ready()
    assert not start_file.exists()
    start_file.write_text(str(time.time()))
    for _ in range(30):
        if (private/'armed').exists():break
        time.sleep(1)
    assert (private/'armed').is_file()
    for i in range(8):
        assert time.time()-float(start_file.read_text())<480
        (private/f'create-{i}').touch(exist_ok=False)
        api('compute','droplet','create',names[i],'--image','ubuntu-24-04-x64','--region',REGIONS[i],'--size',sku,'--ssh-keys',keyid,'--user-data-file',private/(names[i]+'.sh'),mutate=True)
        print('Created',names[i],flush=True)
    hosts=owned()
    assert len(hosts)==8
    print("Created IDs",sorted(h['id'] for h in hosts.values()),flush=True)
def remaining():
    live=owned()
    assert (private/'armed').is_file() and not (private/'finish').exists()
    assert len(live)>0 and len(live)<=8
    assert len(api('compute','droplet','list'))==len(live)
    for i in range(8):
        if i in live: continue
        assert not status()['stop'] and time.time()-float(start_file.read_text())<900
        if i in owned(): continue
        (private/f'create-{i}').touch()
        api('compute','droplet','create',names[i],'--image','ubuntu-24-04-x64','--region',REGIONS[i],'--size',sku,'--ssh-keys',keyid,'--user-data-file',private/(names[i]+'.sh'),mutate=True)
        print('Created',names[i],flush=True)
        time.sleep(3)
    assert len(owned())==8

def links():
    live=owned()
    assert len(live)==8
    nets={d['region']:d['id'] for d in api('vpcs','list') if d['default'] and d['region'] in REGIONS}
    assert len(nets)==4 and all(d['vpc_uuid']==nets[REGIONS[i]] for i,d in live.items())
    prior={x['name'] for x in api('vpcs','peerings','list') or []}
    for label,(a,b) in link_names.items():
        if label in prior:continue
        print('Connect',a,b,flush=True)
        (private/label).touch()
        api('vpcs','peerings','create',label,'--vpc-ids',nets[a]+','+nets[b],mutate=True)
    print('Connection requests complete')
def inspect():
    live=owned()
    print("Owned workers:",[(i,x["id"],x["status"]) for i,x in sorted(live.items())])
    links=[(x['name'],x.get('status')) for x in api('vpcs','peerings','list') or [] if x['name'] in link_names]
    print("Links:",links)
    if len(live)==8 and all(h["status"]=="active" for h in live.values()):
        rows=[]
        for i,h in sorted(live.items()):
            ips={x['type']:x['ip_address'] for x in h['networks']['v4']}
            rows.append(dict(slot=i,region=REGIONS[i],public=ips['public'],private=ips['private']))
        if not inventory.exists():write(inventory,rows)
        assert json.loads(inventory.read_text())==rows
        print("Inventory verified")
def clean():
    live=owned()
    for i,h in live.items():
        if h['status'] in ('archive','new'): continue
        print('Destroy',h['name'],h['id'],flush=True)
        api('compute','droplet','delete',h['id'],'--force',mutate=True)
    for x in api('vpcs','peerings','list') or []:
        if x['name'] in link_names and (private/x['name']).is_file() and x.get('status')!='DELETING':
            print('Remove link',x['name'],flush=True)
            api('vpcs','peerings','delete',x['id'],'--force',mutate=True)
    for x in api('compute','ssh-key','list') or []:
        if x['id']==keyid and x['name']==prefix:
            print("Remove ephemeral key",keyid,flush=True)
            api('compute','ssh-key','delete',keyid,'--force',mutate=True)
    still=bool(owned()) or any(x['name'] in link_names for x in api('vpcs','peerings','list') or []) or any(x['id']==keyid for x in api('compute','ssh-key','list') or [])
    if not still: print("Verified no study VMs, peerings or remote key",flush=True)
    return not still
def watch():
    # A separate process checks a local heartbeat. It does not launch trials.
    assert not start_file.exists()
    ready()
    print("Waiting for fleet start",flush=True)
    for _ in range(1200):
        if start_file.exists():break
        time.sleep(1)
    else:return
    (private/'armed').touch(exist_ok=False)
    while True:
        stamp=max([p.stat().st_mtime for p in [start_file,Path("progress.jsonl"),Path("heartbeat")] if p.exists()])
        if (private/'finish').exists() or status()['stop'] or time.time()-stamp>1200:
            break
        time.sleep(10)
    print('Teardown started',status(),flush=True)
    for _ in range(40):
        try:
            if clean():return
        except Exception as exc:print("Cleanup retry",str(exc)[:350],flush=True)
        time.sleep(20)
    raise RuntimeError('Manual cleanup required')
if __name__=='__main__':
    dict(remaining=remaining,check=ready,orders=orders,links=links,inspect=inspect,watch=watch,cleanup=clean)[sys.argv[1]]()
