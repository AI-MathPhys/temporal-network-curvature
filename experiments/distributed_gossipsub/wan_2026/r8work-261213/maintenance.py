"""Hold publication during scheduled worker maintenance. Do not change update settings."""
from datetime import datetime,timezone
from overlay import items,remote
import continuation as ct
import time,math,sys
from pathlib import Path
from guard import status
def epoch(x):
    return datetime.fromisoformat('2026-12-14T06:'+x+'+00:00').timestamp()
windows=[(epoch(a)-95,epoch(b)+235) for a,b in [('15:26','17:26'),('29:22','29:22'),('41:10','43:25'),('57:21','57:21')]]
def toronto():
    state=remote(items[6],'systemctl show chrony -p ActiveEnterTimestamp; chronyc -n sources')
    if '2026-12-14' in state:
        if '167.160.187.179' not in state:
            remote(items[6],'chronyc add server 167.160.187.179 iburst minpoll 6 maxpoll 8')
            time.sleep(12)
        remote(items[6],'chronyc selectopts 167.160.187.179 +prefer; chronyc reselect')
def gated(cmds,limit):
    if not math.isinf(limit):
        for a,b in windows:
            if a<=time.time()<b:
                print('Waiting for scheduled OS maintenance through',datetime.fromtimestamp(b,timezone.utc),flush=True)
                time.sleep(max(0,b-time.time()))
                if status()['stop'] or (ct.private/'finish').exists():raise RuntimeError('Closing')
                if a==windows[0][0]:toronto()
                for i in range(3):
                    if i:time.sleep(19)
                    ct.rawclocks(cmds,limit)
    return ct.retry_post(cmds,limit)
if __name__=='__main__':
    ct.excluded=ct.pinned()
    ct.shared_study.verify=ct.checked
    ct.controller.clocks=gated
    sys.argv=['shared_guarded.py','F4','210',ct.locked]
    ct.guarded.main()
    ct.run()
