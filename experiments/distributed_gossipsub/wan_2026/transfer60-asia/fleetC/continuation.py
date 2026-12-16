"""Separate fleet C. Keep the first fleet's training record and exact assignments."""
from capacity import base, private
import sys,json
sys.path.insert(0,str(base.parent/"study"))
import study as s
from study import read,sha,check
LOCK="8ed748ce7827df5adfbeb18ecb367b8398e66d232cc59d1320aa084f12a7f358"
a=base.parent/"live"
B=base.parent/"fleetB"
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
    b=B
    receipt=read(b/"teardown.json")
    check(receipt["verified_empty"] and receipt["pre_tax_estimate"]<4.30,"fleet B cost or cleanup")
    bdata=b/"measurements"
    check((b/"phase-lock.sha256").read_text().strip()==LOCK,"B lock mismatch")
    bmeta=read(bdata/"campaign.json")
    check(bmeta==dict(plan,inventory_sha=bmeta["inventory_sha"],hosts_sha=bmeta["hosts_sha"]),"B metadata")
    log=[json.loads(x) for x in (b/"progress.jsonl").read_text().splitlines()]
    check([(x["order"],x["trial"]) for x in log]==[(r["order"],r["run_id"]) for r in rows[80:182]],"B order mismatch")
    for r in rows[80:182]:
        s.verify(bdata,r,cfg,bmeta,phases)
    p=bdata/rows[182]["run_id"]
    m=read(p/"manifest.json")
    check(m["trial"]==rows[182] and not (p/"summary.json").exists(),"trial 183 status")
    try:
        s.controller.clock_envelope(m,read(p/"post.json"))
    except ValueError as e:
        check(str(e)=="clock series did not cover publication","wrong interruption")
    else:raise ValueError("clock failure not reproduced")
    todo=rows[183:]
    check([r["order"] for r in todo]==list(range(184,253)) and all(not (bdata/r["run_id"]).exists() for r in todo),"only unmeasured assignments permitted")
    check(len({r["block_id"] for r in todo[1:]})==17 and todo[0]["block_id"]==rows[182]["block_id"],"interrupted block")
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
    s.write(second/"continuation.json",dict(phase_sha=LOCK,training_fleet=sha(first/"campaign.json"),prior_teardown=sha(a/"teardown.json"),orders=[r["order"] for r in todo],interruptions=[80,183],fleetB_teardown=sha(B/"teardown.json")))
    dep=s.controller.remote("robust",inv,key,s.BIN,known_hosts=known)
    for r in todo:
        check(sha(pred)==LOCK and not (first/r["run_id"]).exists() and not (B/"measurements"/r["run_id"]).exists(),"order or lock")
        guarded(second/r["run_id"],cfg,r,s.BIN,dep,phases=phases[r["schedule"]])
        result=s.verify(second,r,cfg,meta,phases)
        print(r["run_id"],result["max_clock_ms"],result["quality_ok"],flush=True)

