from overlay import *
from core.controller import check_clock
def sample(h):
    cmd='chronyc -c tracking'
    return check_clock(remote(h,cmd))
passed=0
for i in range(24):
    vals=parallel(sample,items)
    pair=sum(sorted(vals)[-2:])
    print(i,round(vals[0],3),round(pair,3),flush=True)
    passed=passed+1 if pair<=7 else 0
    if passed>=3:break
    time.sleep(20)
assert passed>=3
