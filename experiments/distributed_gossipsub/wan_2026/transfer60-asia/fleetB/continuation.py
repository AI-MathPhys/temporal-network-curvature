"""Separate fleet B. Keep the first fleet's training record and exact assignments."""
from capacity import base, private
import sys,json
sys.path.insert(0,str(base.parent/"study"))
import study as s
from study import read,sha,check
LOCK="8ed748ce7827df5adfbeb18ecb367b8398e66d232cc59d1320aa084f12a7f358"
a=base.parent/"live"
first=a/"measurements"
second=base/"measurements"
pred=first/"predictions.json"

def previous():
    cfg,rows=s.design()
    plan=s.metadata(cfg,rows)
    check(plan==read(s.BASE/"plan/design.json"),"design")
    ta=read(a/"teardown.json")
    check(ta["verified_empty"] and ta["pre_tax_estimate"]<2,"fleet A cost or teardown")
    check(sha(pred)==LOCK==(a/"phase-lock.sha256").read_text().strip(),"phase digest")
    meta=read(first/"campaign.json")
    check(meta==dict(plan,inventory_sha=meta["inventory_sha"],hosts_sha=meta["hosts_sha"]),"original metadata")
    lock=read(pred)
    cal={r["run_id"]:sha(first/r["run_id"]/"checksums.json") for r in rows[:12]}
    s.lockcheck(lock,lock["vector_sha"],meta,cal)
    phases=lock["fit"]["phases"]
    log=[json.loads(l) for l in (a/"progress.jsonl").read_text().splitlines()]
    check([(x["order"],x["trial"]) for x in log]==[(r["order"],r["run_id"]) for r in rows[:79]],"prior trial order")
    for r in rows[:79]:
        s.verify(first,r,cfg,meta,phases)
    partial=first/rows[79]["run_id"]
    check(read(partial/"manifest.json")["trial"]==rows[79] and not (partial/"summary.json").exists(),"interrupted trial")
    todo=rows[80:]
    check([r["order"] for r in todo]==list(range(81,253)) and all(r["stage"]=="F4" and r["requires_prediction_lock"] and not (first/r["run_id"]).exists() for r in todo),"untouched")
    check(len(set(r["block_id"] for r in todo))==43 and not set(r["block_id"] for r in todo).intersection(r["block_id"] for r in rows[:80]),"split block")
    return cfg,todo,plan,phases

def execute(guarded):
    cfg,todo,plan,phases=previous()
    inv,key,known=(private/k for k in ("wg.json","worker","hosts"))
    hosts=read(inv)
    check(len(hosts)==8 and all(h["size"]=="c-4" for h in hosts) and [h["region"] for h in hosts]==cfg["infrastructure"]["hosts"],"replacement inventory")
    meta=dict(plan,inventory_sha=sha(inv),hosts_sha=sha(known))
    check(meta["hosts_sha"]!=read(first/"campaign.json")["hosts_sha"],"fleet identity")
    check((base/"phase-lock.sha256").read_text().strip()==LOCK,"wrong lock")
    second.mkdir()
    s.write(second/"campaign.json",meta)
    s.write(second/"continuation.json",dict(phase_sha=LOCK,training_fleet=sha(first/"campaign.json"),prior_teardown=sha(a/"teardown.json"),orders=[r["order"] for r in todo],interruption=80))
    dep=s.controller.remote("robust",inv,key,s.BIN,known_hosts=known)
    for r in todo:
        check(sha(pred)==LOCK and not (first/r["run_id"]).exists(),"order or lock")
        guarded(second/r["run_id"],cfg,r,s.BIN,dep,phases=phases[r["schedule"]])
        result=s.verify(second,r,cfg,meta,phases)
        print(r["run_id"],result["max_clock_ms"],result["quality_ok"],flush=True)
