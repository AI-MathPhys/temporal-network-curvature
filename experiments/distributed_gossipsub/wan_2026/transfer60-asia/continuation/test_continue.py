import audit,continuation as c
from audit import s
from unittest.mock import patch
import launch,guarded60
from pathlib import Path
def test_statistics():
    data=[]
    for r in audit.rows[12:]:
        x=1000+s.ARMS.index(r["schedule"])*7+r["order"]%3
        z=dict(counts=dict(on_time=x),quality_ok=r["order"]!=42,deadline_interval=[0.1,0.2],routes={"sgp1->lon1":dict(by140=x,by200=x,observed=x,total=38400),"nyc1->lon1":dict(by140=0,by200=0,observed=0,total=63200)})
        data.append((r,z))
    orig=s.report(data)
    new=audit.summarize_fleet(data,60)
    assert new["strict_complete"]==orig["strict_complete"]==59
    for o,n in zip(orig["comparisons"],new["comparisons"]):
        for k in ("guided_pct","control_pct","mean_gain_pp","p","holm_p","wins","ties","paired_counts","bootstrap95_pp"):
            assert o[k]==n[k]
        assert n["clock_pp"]==[o["clock_lower_pp"],o["clock_upper_pp"]]

def test_untouched(tmp_path):
    cfg,todo,plan,phases=c.previous()
    assert len(todo)==172
    with patch.object(c,"private",tmp_path),patch.object(c,"second",tmp_path/"sim"),patch.object(c,"base",tmp_path),patch.object(c.s.controller,"remote",return_value=None),patch.object(c.s,"verify",return_value={"max_clock_ms":2,"quality_ok":True}):
        (tmp_path/"hosts").write_text("fake")
        (tmp_path/"phase-lock.sha256").write_text(c.LOCK)
        s.write(tmp_path/"wg.json",[dict(size="c-4",region=r) for r in cfg["infrastructure"]["hosts"]])
        planned=[]
        def fake(p,cfg,r,b,d,phases):
            planned.append((r["order"],phases))
        c.execute(fake)
        assert planned==[(r["order"],phases[r["schedule"]]) for r in todo]

