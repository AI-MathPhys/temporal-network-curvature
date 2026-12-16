"""Exploratory fit only. No formal prediction lock or holdout runs."""
from shift_pilot import root, plan, json, digest, csv
from experiments.distributed_gossipsub.digitalocean.model import optimize, sample_blocks
from statistics import mean

spec = json.loads((root / "design.json").read_text())
assert spec==plan()
with (root / "results.csv").open() as f:
    trials = list(csv.DictReader(f))
assert len(trials)==57 and all(t["passed"]=="True" for t in trials)
with (root / "hosts.csv").open() as f:
    hostrows=list(csv.DictReader(f))
assert len(hostrows)==114
excluded = {h["run"] for h in hostrows if float(h["phase_p95_ms"])>3 or float(h["phase_median_ms"])>1}
bad_reps = {r["rep"] for r in trials if r["run"] in excluded and r["peers"]=="32" and
            r["cap"]=="2" and r["schedule"] in ("synchronized","staggered")}
with (root / "contrasts.csv").open() as f:
    subset=[r for r in csv.DictReader(f) if r["rep"] not in bad_reps]
print("Host sensitivity excludes",sorted(excluded),"shift blocks kept",len(subset)//3)
print("Minimum paired advantage",min(float(r["staggered_minus_synchronized_low_pp"]) for r in subset))
rows = [r for r in spec["rows"] if r["stage"]=="F1" and r["group"]=="original"
        and r["val_cap"]==0 and r["shift_ms"]==0 and r["schedule"]!="bursty"]
assert len(rows)==9 and not excluded.intersection(r["run_id"] for r in rows)
for r in rows:
    p=root/r["run_id"]
    assert all(digest((p/name).read_bytes())==sha for name,sha in json.loads((p/"checksums.json").read_text()).items())
blocks = sample_blocks(root, rows)
fit = optimize(blocks, spec["config"])
report = dict(mode="exploratory_pilot_only", input_runs=[r["run_id"] for r in rows],
              interpretation="Forecast of validation overflow only. Evaluated by resampling calibration data. No holdout or live guided tests.",
              grid_warning="5 ms phase steps are smaller than the allowed 8 ms clock uncertainty.",
              host_sensitivity_exclusions=sorted(excluded), complete_host_filtered_shift_blocks=len(subset)//3,
              min_host_filtered_advantage_pp=min(float(r["staggered_minus_synchronized_low_pp"]) for r in subset),
              fit=fit)
(root/"exploratory-fit.json").write_text(json.dumps(report,indent=2,allow_nan=False)+"\n")
print(fit)
