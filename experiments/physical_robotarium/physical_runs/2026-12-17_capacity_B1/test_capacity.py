"""Motion gates and deliberate corruptions of local simulator records."""
import json
import numpy as np
import pytest
from build import ROOT, COUNTS
from controller import OfferTour, Shuttles, initial_layout, offers, DT
from replay import replay, parse, INFO


@pytest.fixture
def sample():
    row=json.loads((ROOT/"plan.json").read_text())["trials"][0]
    d=ROOT/"work"/row["name"]
    return row,parse(d/"stdout.log"),d/(row["name"]+".npz")


@pytest.mark.parametrize("arm",["A","B"])
def test_budget(arm):
    for seed in range(930001,930011):
        counts=[n for col in offers(seed,arm) for n in np.bincount(col,minlength=3)]
        assert sorted(counts,reverse=True)==COUNTS[arm]


def test_contact_reset():
    xy=initial_layout(930001)[:2]
    t=OfferTour(xy)
    for i in range(10):
        assert not t.update(xy,i*DT)
    off=xy.copy()
    off[0,t.groups[0][0]]-=.1
    assert not t.update(off,10*DT)
    for i in range(11,21):
        assert not t.update(xy,i*DT)
    assert len(t.update(xy,21*DT))==2 and t.stage==1
    assert not t.update(xy,22*DT)


def test_motion():
    task=Shuttles(initial_layout(930001)[:2],[0,0,2,0,0,0,0,0])
    i=0
    def hold(xy,n):
        nonlocal i
        for _ in range(n):
            task.update(i,xy)
            i+=1
    hold(task.home,50)
    assert sum(task.done)==0
    hold(task.away,10)
    hold(task.home,11)
    assert sum(task.done)==0
    hold(task.away,11)
    hold(task.home,10)
    assert sum(task.done)==0
    hold(task.home,30)
    assert sum(task.done)==1
    for _ in range(2):
        hold(task.away,11)
        hold(task.home,11)
    assert task.done==[0,0,2,0,0,0,0,0]


def test_acceptance_without_physical_motion_is_zero(sample):
    row,s,_=sample
    s.update(milestones=[],completed=[0]*8,score=0,final=s["task_start"],travel_m=[0.]*8)
    rec=replay(s,row)
    assert rec["completed"]==0 and rec["unfinished"]==10


def test_missing_return(sample):
    row,s,_=sample
    j,phase,*_=s["milestones"].pop()
    assert phase%2==0
    s["score"]-=1
    s["completed"][j]-=1
    assert replay(s,row)["unfinished"]==1


@pytest.mark.parametrize("fault",["accept","slots","visit","stop","score","seed","out_of_order","tour"])
def test_corrupt_log(sample,fault):
    row,s,_=sample
    if fault=="accept":
        s["offers"][0][-1]=False
    elif fault=="slots":
        s["slots"][0].reverse()
    elif fault=="visit":
        s["visits"][0][-1]=.47
    elif fault=="stop":
        s["stopped"]=False
    elif fault=="score":
        s["score"]+=1
    elif fault=="seed":
        s["seed"]+=1
    elif fault=="out_of_order":
        s["milestones"][0][1]=1
    elif fault=="tour":
        s["schedule_complete"]=False
    with pytest.raises(ValueError):
        replay(s,row)


def test_no_motion_with_reported_credit(sample):
    row,s,path=sample
    with np.load(path) as z:
        p=z["poses"]
    p[INFO:]=p[INFO]
    with pytest.raises(ValueError,match="Trace contradicts dwell"):
        replay(s,row,p)


def test_missing_or_duplicate(tmp_path,sample):
    path=tmp_path/"log.txt"
    line="TNCB_RESULT "+json.dumps(sample[1])+"\n"
    for n in (0,2):
        path.write_text(line*n)
        with pytest.raises(ValueError):
            parse(path)
