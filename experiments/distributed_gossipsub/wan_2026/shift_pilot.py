"""Exploratory private SFO3/NYC3 pilot. No provisioning or holdout execution."""
from pathlib import Path
import json
import csv
import sys
import time
import tempfile

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / "source"))
from experiments.distributed_gossipsub.digitalocean import controller as ctl
from experiments.distributed_gossipsub.digitalocean.design import design, digest, write, topology, schedule

root = base / "do-pilot-261213"
binary = base / "wan-linux"
key = Path.home() / ".ssh" / "tnc-pilot-261213"
scale = base / "wan-pair-linux"
scale_sha = "b0ecade6898c95745b3b64749796337093ce3a1a2e2f6b3b8f7c235c545c3e0c"

def needs_pair_limit(r):
    from collections import Counter
    required=max(Counter((x,y%2) for a,b in topology(r) for x,y in ((a,b),(b,a))).values())
    assert required <= 10
    return required > 8


def plan():
    cfg, source = design("primary")
    cfg["programme"] = "timing_pilot"
    cfg["status"] = "exploratory_only"
    cfg["stages"] = {k:cfg["stages"][k] for k in ["F0","F1"]}
    cfg["clock_targets"]["cross_vm_error_bound_ms"] = 8
    cfg["infrastructure"].update(size=["s-4vcpu-8gb-240gb-intel","s-4vcpu-8gb"],
                                 disk_gb_per_vm=[240,160], cpu="shared", rates_usd_h=[0.095,0.071])
    rows = []
    def add(r, shift=0, group="original", **changes):
        q = dict(r, **changes)
        q.update(order=len(rows)+1, shift_ms=shift, group=group, execution_mode="timing_pilot",
                 run_id=f"shift_{len(rows)+1:02d}_{group}_{shift:+d}_" + r["run_id"])
        rows.append(q)
    for r in source:
        if r["stage"] == "F0":
            add(r)
    for rep in range(3):
        block = [r for r in source if r["stage"] == "F1" and r["replicate"] == rep]
        pair = [next(r for r in block if r["val_cap"] == 2 and r["schedule"] == s)
                for s in ("staggered", "synchronized")]
        others = [r for r in block if r not in pair]
        for j in range(3):
            shift = (-8,0,8)[(j+rep)%3]
            for r in others[3*j:3*j+3]:
                add(r)
            for r in pair[::1 if (rep+j)%2 == 0 else -1]:
                add(r,shift,"stress" if shift else "original")
        add(others[-1])
        add(pair[0],group="capacity1",val_cap=1,block_id=f"cap1_{rep}")
        add(pair[0],group="scale64",n_nodes=64,block_id=f"scale64_{rep}")
    assert len(rows) == 57 and sum(r["group"]=="original" for r in rows)==39
    for r in rows:
        r["run_id"] = f"shift_{r['order']:02d}_{r['group']}_{r['shift_ms']:+d}_{r['n_nodes']}p_k{r['val_cap']}_{r['schedule']}"
    return dict(config=cfg,rows=rows,worker=digest(binary.read_bytes()),
                controller=digest(Path(ctl.__file__).read_bytes()),
                rules=["No confirmatory use or selective replacement.",
                       "Positive shift delays NYC3 publisher and receiver epochs together.",
                       "Keep every completed run. Exclude timing failures from deadline analysis.",
                       "Reported 140 ms reach brackets use 8 ms for cross-VM events.",
                       "A ceiling warning means staggered lower reach >= 99% on average.",
                       "For timing contrasts use only complete passing matched sets."])


def audit(spec):
    rows = []
    for r in spec["rows"]:
        path = root/r["run_id"]
        if not (path/"checksums.json").exists():
            break
        j = lambda f: json.loads((path/f).read_text())
        sums = j("checksums.json")
        assert {"0.jsonl.gz","1.jsonl.gz","manifest.json","post.json","resources.json","summary.json"} <= sums.keys()
        assert all(digest((path/k).read_bytes()) == v for k,v in sums.items())
        m = j("manifest.json")
        assert m["mode"]=="timing_pilot" and m["trial"]==r
        assert m["worker"]==(scale_sha if needs_pair_limit(r) else spec["worker"])
        assert m["epoch_offsets_ns"] == [0,r["shift_ms"]*1000000]
        assert m["start"]["Schedule"] == schedule(spec["config"],r)
        assert m["manifest"]["Edges"] == [list(e) for e in topology(r)]
        s = ctl.summarize(path,spec["config"])
        # Integer histogram keys become strings in JSON.
        assert json.loads(json.dumps(s,allow_nan=False)) == j("summary.json")
        den = s["scheduled"]*(r["n_nodes"]-1)
        rows.append(dict(run=r["run_id"],group=r["group"],rep=r["replicate"],peers=r["n_nodes"],
                         cap=r["val_cap"],schedule=r["schedule"],shift_ms=r["shift_ms"],
                         clock_ms=s["max_clock_ms"],median_ms=s["phase_median_ms"],p95_ms=s["phase_p95_ms"],
                         connected=s["mesh_connected"],published=s["counts"]["published"],
                         failed=s["counts"].get("failed",0),drops=s["counts"]["drops"],
                         unique=s["unique"],possible=den,delivery_pct=100*s["unique"]/den,
                         low_pct=100*s["deadline_interval"][0] if s["quality_ok"] else "",
                         high_pct=100*s["deadline_interval"][1] if s["quality_ok"] else "",
                         local_ok=s["local_checks_ok"],clock_ok=s["clock_ok"],passed=s["quality_ok"]))
    if rows:
        with (root/"results.csv").open("w",newline="") as f:
            w=csv.DictWriter(f,fieldnames=rows[0])
            w.writeheader()
            w.writerows(rows)
    print(len(rows),"verified,",sum(r["passed"] for r in rows),"passed",flush=True)
    return rows


def main(action):
    spec=plan()
    if action=="test":
        assert ctl.adjusted_ns(35,10,1,0,[0,8])==33
        assert ctl.adjusted_ns(35,10,0,1,[0,8])==17
        assert ctl.adjusted_ns(35,10,2,0,[0,8])==25
        for rep in range(3):
            pairs=[r for r in spec["rows"] if r["replicate"]==rep and r["n_nodes"]==32
                   and r["val_cap"]==2 and r["schedule"] in ("staggered","synchronized")]
            assert len(pairs)==6 and len({(r["schedule"],r["shift_ms"]) for r in pairs})==6
            assert all(topology(r)==topology(pairs[0]) for r in pairs)
        with tempfile.TemporaryDirectory(dir=base) as tmp:
            for r in pairs[::2]:
                s=ctl.trial(Path(tmp)/r["run_id"],spec["config"],r,base/"wan.exe",short=True,pilot_shift_ms=r["shift_ms"])
                print(r["shift_ms"],s["mode"],s["counts"]["published"],s["counts"]["clock_violation"],flush=True)
        return
    if action=="prepare":
        root.mkdir()
        write(root/"design.json",spec)
        print(digest((root/"design.json").read_bytes()))
        return
    assert spec==json.loads((root/"design.json").read_text())
    done=audit(spec)
    if action=="audit":
        return
    assert action in ("first","remaining","clock")
    if action=="first":
        assert not done
    if action=="remaining":
        assert done and done[0]["connected"] and done[0]["published"]==800
    dep=ctl.remote("primary",root/"inventory.json",key,binary,known_hosts=root/"hosts")
    end=time.monotonic()+6000
    for i in range(12):
        try:
            clocks=ctl.clocks(dep[1],float("inf"))
            bound=sum(map(ctl.check_clock,clocks))
            print("Pairwise preflight ms",round(bound,4),flush=True)
            write(root/f"preflight_{time.time_ns()}.json",clocks)
            if bound <= 8:
                break
        except ValueError as e:
            print(str(e),flush=True)
        time.sleep(15)
    else:
        raise ValueError("initial clock gate failed")
    if action=="clock":
        return
    scale_dep = None
    for r in spec["rows"][len(done):1 if action=="first" else None]:
        if time.monotonic()>end:
            raise TimeoutError("session exceeded 100 min")
        path = root/r["run_id"]
        trial_dep = dep
        exe = binary
        if needs_pair_limit(r):
            exe = scale
            assert digest(exe.read_bytes()) == scale_sha
            if scale_dep is None:
                scale_dep=ctl.remote("primary",root/"inventory.json",key,exe,known_hosts=root/"hosts")
            trial_dep = scale_dep[0], [cmd+["export TNC_PRIVATE_PAIR="+",".join(scale_dep[0])+";"] for cmd in scale_dep[1]], scale_dep[2]
        for attempt in range(3):
            if path.exists():
                # Only retry handshake failures before the start manifest was issued.
                if {p.name for p in path.iterdir()} != {"0.stderr","1.stderr"} or not any(
                    "failed to dial" in p.read_text() for p in path.glob("*.stderr")
                ):
                    raise RuntimeError("unexpected partial trial, review required")
                dest=root/"startup-errors"/(path.name+"_"+str(time.time_ns()))
                dest.parent.mkdir(exist_ok=True)
                path.rename(dest)
                print("Archived pre-start failure",dest.name,flush=True)
            try:
                s=ctl.trial(path,spec["config"],r,exe,trial_dep,pilot_shift_ms=r["shift_ms"])
                break
            except RuntimeError:
                if attempt==2 or not path.exists() or (path/"manifest.json").exists():
                    raise
                time.sleep(3)
        print(r["run_id"],"pass",s["quality_ok"],"clock",round(s["max_clock_ms"],3),
              "p95",round(s["phase_p95_ms"],3),"delivered",s["unique"],flush=True)
    audit(spec)


if __name__=="__main__":
    main(sys.argv[1])
