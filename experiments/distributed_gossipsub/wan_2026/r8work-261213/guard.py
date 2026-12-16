"""Time and total transmitted traffic guard. Uses all eight machines from the first rental,
all eth0 and eth1 TX including same-region, and the larger rounded hourly rate."""
import time, json, sys
from pathlib import Path
from workers import private
start_file=private/'first-start'
def status():
    hours=max(0,(time.time()-float(start_file.read_text()))/3600)
    usage=Path('tx.txt')
    gib=float(usage.read_text()) if usage.exists() else 0
    cost=hours*8*.096+gib*.01
    return dict(hours=hours,total_tx_GiB=gib,estimate=cost,stop=cost>=15.75 or hours>=17.5)
def usage_update(path):
    res=json.loads((path/'resources.json').read_text())
    if len(res)!=8:raise RuntimeError('missing host counters')
    sent=sum(int(x['after'][nic].split()[9]) for x in res for nic in ('eth0:', 'eth1:'))
    gib=sent/2**30
    out=Path('tx.txt')
    if out.exists() and gib<float(out.read_text()):raise RuntimeError('network counter reset')
    temp=out.with_suffix('.partial')
    temp.write_text(str(gib))
    temp.replace(out)
    return status()
if __name__=='__main__':print(status())
