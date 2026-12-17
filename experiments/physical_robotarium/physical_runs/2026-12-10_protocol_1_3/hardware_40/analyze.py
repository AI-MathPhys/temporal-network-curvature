"""Check the physical archive and reproduce the paired results from the original logs."""
import csv
import itertools
import json
import math
from pathlib import Path
import ast
import os
import hashlib
import numpy as np

out = Path(__file__).resolve().parent
b = out.parent

def sha(f):
    # Some calibration paths exceed MAX_PATH on deeply nested Windows checkouts.
    if os.name == "nt" and len(str(f)) >= 260:
        f = Path("\\\\?\\" + str(f.resolve(strict=False)))
    with f.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(f):
    return json.loads(f.read_text(encoding="utf8"))


def write(f, x):
    f.write_text(json.dumps(x, indent=2, allow_nan=False)+"\n", encoding="utf8", newline="\n")


rows = read(b / "submission_manifest.json")
plan = read(b / "physical_plan.json")


def verify():
    for name, checksum in read(b / "publication_checksums.json").items():
        assert sha(b / name) == checksum, name
    payload = plan["payload"]
    frozen = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False)
    assert hashlib.sha256(frozen.encode()).hexdigest() == plan["payload_sha256"]
    assert len(rows) == len({r["title"] for r in rows}) == 40
    for r, z in zip(rows, payload["trials"], strict=True):
        for key in ("script", "script_sha256", "title", "submission_order", "organization",
                    "mechanism", "seed", "validated_simulator_report_sha256",
                    "number_of_robots", "estimated_duration_seconds"):
            assert r[key] == z[key]
        assert sha(b / r["script"]) == r["script_sha256"]
        report = "{organization}_{mechanism}_{seed}.json".format(**r)
        assert sha(b / "simulation_validation/reports" / report) == r["validated_simulator_report_sha256"]
        tree = ast.parse((b / r["script"]).read_text(encoding="utf8"))
        expected = dict(CONDITION_ORGANIZATION=r["organization"], CONDITION_MECHANISM=r["mechanism"],
                        TRIAL_SEED=r["seed"], N_ROBOTS=8)
        values = {n.targets[0].id: ast.literal_eval(n.value) for n in tree.body
                  if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
                  and n.targets[0].id in expected}
        assert values == expected
    print("Verified frozen plan, publication inventory, all 40 scripts and simulator records")


def csv_out(name, data):
    with (out/name).open("w", newline="", encoding="utf8") as f:
        writer = csv.DictWriter(f, fieldnames=list(data[0]))
        writer.writeheader()
        writer.writerows(data)

def audit(r, receipt):
    assert r["run_id"] == receipt["run_id"] and r["portal_url"] == receipt["url"]
    assert r["completed_utc"] == receipt["completed_utc"] and r["status"] == "completed"
    f = out/receipt["log"]
    assert sha(f) == receipt["sha256"]
    lines = f.read_text(encoding="utf8").splitlines()
    retry = "Exception occurred: Starting the Experiment Failed... The middleware was unable to start the experiment"
    errors = [i for i,line in enumerate(lines) if retry in line]
    assert all(i < len(lines)-4 for i in errors)
    assert "Initializing 8 robots" in lines[-4] and "At initial conditions... Starting Experiment" in lines[-3]
    assert lines[-2].endswith("Starting Experiment")
    assert len(lines) == len(errors)+6 and "Axes3D" in lines[0] and "Axes3D" in lines[1]
    s = json.loads(lines[-1])
    sim = read(b/"simulation_validation/reports"/(s["run_id"].removeprefix("robotarium_")+".json"))["result"]
    assert all(s[k] == r[k] == sim[k] for k in ("organization","mechanism","seed"))
    assert all(s[k]==sim[k] for k in ("parameters","protocol_version","pairings","information_duration_s","navigation_duration_s"))
    assert s["n_robots"] == 8 and s["schedule_complete"] and s["tour_completion_s"] < s["information_duration_s"]
    visits, cues = s["tour_contacts"], s["exchanges"]
    assert len(visits) == len(s["tour_waypoint_completions"]) == 36
    assert len({(v["epoch"],v["stage"],v["i"]) for v in visits}) == 36
    assert all(sorted(v["j"] for v in visits if v["epoch"]==epoch)==list(range(2,8)) for epoch in range(6))
    assert len(cues) == s["n_beacon_encounters"] == 12 and len(s["pairings"]) == 6
    assert sorted((e["epoch"],e["sender"],e["receiver"]) for e in cues)==sorted(
        (epoch,i,j) for epoch,pairs in enumerate(s["pairings"]) for i,j in pairs)
    assert all(0<=e["distance_m"]<=.46 and e["time_s"]-e["start_s"]>=.30-1e-9 for e in visits+cues)
    assert all(any((v["i"],v["j"],v["epoch"],v["time_s"],v["distance_m"])==
        (e["sender"],e["receiver"],e["epoch"],e["time_s"],e["distance_m"]) for v in visits) for e in cues)
    counts=[0]*8
    confident=[True, True]+[False]*6
    for e in cues:
        j=e["receiver"]
        counts[j]+=1
        confident[j]=(confident[j] or e["success"]) if r["mechanism"]=="single_cue" else counts[j]>=3
        assert confident[j]==e["confident"]
    assert counts==s["per_robot_encounters"] and sorted(counts[2:])==([0]*4+[6]*2 if r["organization"]=="persistent" else [2]*6)
    poses=np.array(s["final_poses"])
    assert poses.shape==(3,8) and np.isfinite(poses).all()
    theta=np.arange(8)*math.pi/4
    targets=np.array([[.95],[0]])+.34*np.array([np.cos(theta),np.sin(theta)])
    distances=np.linalg.norm(poses[:2]-targets,axis=0)
    assert np.allclose(distances,s["per_robot_error_m"],atol=1e-8,rtol=0)
    arrived=((distances<=.28)&confident).tolist()
    assert arrived==s["per_robot_arrived"] and sum(arrived[2:])/6==s["uninformed_arrival_fraction"]
    assert sum(confident[2:])/6==s["uninformed_confident_fraction"]
    assert sum(arrived[2:]) == r["physical_arrivals"]
    first=s["first_arrival_times_s"][2:]
    assert all((x is None and not a) or (x is not None and c and 0<=x<=s["navigation_duration_s"]+1e-8)
               for x,a,c in zip(first,arrived[2:],confident[2:],strict=True))
    assert len(s["encounters"])==s["n_proximity_episodes"]
    cue_match=all(all(a[k]==z[k] for k in ("sender","receiver","success","confident","observation_count"))
                  and (a["estimate"]==z["estimate"] or np.allclose(a["estimate"],z["estimate"]))
                  for a,z in zip(cues,sim["exchanges"],strict=True))
    return dict(seed=r["seed"],arm=r["title"].split()[2],arrived=sum(arrived[2:]),confident=sum(confident[2:]),
        ever=sum(t is not None for t in first),sim_arrived=sum(sim["per_robot_arrived"][2:]),
        within_26cm=int(sum(c and d<=.26 for c,d in zip(confident[2:],distances[2:]))),
        within_30cm=int(sum(c and d<=.30 for c,d in zip(confident[2:],distances[2:]))),
        sim_same_robots=sim["per_robot_arrived"][2:]==arrived[2:],sim_same_cues=cue_match,
        tour_s=round(s["tour_completion_s"],3),visits=len(visits),exchanges=len(cues),
        raw_episodes=len(s["encounters"]),max_visit_m=max(e["distance_m"] for e in visits),
        min_dwell_s=min(e["time_s"]-e["start_s"] for e in visits),
        min_final_separation_m=min(np.linalg.norm(poses[:2,i]-poses[:2,j]).item() for i,j in itertools.combinations(range(8),2)),
        retries=len(errors),completed_utc=receipt["completed_utc"],url=r["portal_url"])

def summarize(data,field):
    arms=["PS","RS","PU","RU"]
    by_seed={(r["seed"],r["arm"]):r[field] for r in data}
    seeds=sorted(set(r["seed"] for r in data))
    a=np.array([[by_seed[s,c] for c in arms] for s in seeds])
    assert len(data)==a.size==len(by_seed)
    single=a[:,1]-a[:,0]
    uncertain=a[:,3]-a[:,2]
    rng=np.random.default_rng(92017)
    idx=rng.integers(0,len(a),size=(10000,len(a)))
    res={"n_blocks":len(a),"totals":dict(zip(arms,a.sum(axis=0).tolist()))}
    for k,x in [("single",single),("uncertain",uncertain),("interaction",single-uncertain)]:
        res[k]=dict(mean_pp=x.mean().item()*100/6,ci95_pp=(np.quantile(x[idx].mean(axis=1),[.025,.975])*100/6).tolist(),
                    paired_counts=x.tolist())
    return res

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    verify()
    data=[audit(r,h) for r,h in zip(rows,read(out/"receipts.json"),strict=True)]
    csv_out("runs.csv",data)
    res={k:summarize(data,k) for k in ("arrived","ever","confident","sim_arrived","within_26cm","within_30cm")}
    flagged={r["seed"] for r in data if r["retries"]}
    res["excluding_restart_blocks"]=summarize([r for r in data if r["seed"] not in flagged],"arrived")
    res["excluding_first_block"]=summarize([r for r in data if r["seed"]!=910001],"arrived")
    res["calibration"]=plan["payload"]["frozen_calibration_predictions"]["paired_contrasts"]
    write(out/"summary.json",res)
    for k,v in res.items():
        if k!="calibration":print(k,v["totals"],[(key,round(v[key]["mean_pp"],2),np.round(v[key]["ci95_pp"],2).tolist()) for key in ("single","uncertain","interaction")])
    for k in ("tour_s","raw_episodes","max_visit_m","min_dwell_s","min_final_separation_m","sim_same_robots","sim_same_cues"):
        x=[r[k] for r in data]
        print(k,min(x),max(x),np.mean(x))
