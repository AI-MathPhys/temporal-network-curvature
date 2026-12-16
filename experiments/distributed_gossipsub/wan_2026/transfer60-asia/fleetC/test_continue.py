import continuation as c
from continuation import s
from unittest.mock import patch
import launch,guarded60
from pathlib import Path
def test_untouched(tmp_path):
    cfg,todo,plan,phases=c.previous()
    assert len(todo)==69
    with patch.object(c,"private",tmp_path),patch.object(c,"second",tmp_path/"sim"),patch.object(c,"base",tmp_path),patch.object(c.s.controller,"remote",return_value=None),patch.object(c.s,"verify",return_value={"max_clock_ms":2,"quality_ok":True}):
        (tmp_path/"hosts").write_text("fake")
        (tmp_path/"phase-lock.sha256").write_text(c.LOCK)
        s.write(tmp_path/"wg.json",[dict(size="c-4",region=r) for r in cfg["infrastructure"]["hosts"]])
        planned=[]
        def fake(p,cfg,r,b,d,phases):
            planned.append((r["order"],phases))
        c.execute(fake)
        assert planned==[(r["order"],phases[r["schedule"]]) for r in todo]


