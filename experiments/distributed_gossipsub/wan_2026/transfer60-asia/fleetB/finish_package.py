from package_results import *
import shutil,subprocess,sys
r=read(out/"results.json")
controls=dict(staggered="Ordinary",grouped_staggered="Grouped",delay_aware="Delay-aware",curvature_guided="Guided")
routes=[]
metrics=[]
lines=["# GossipSub delivery across four regions","",
"14 December 2026 · DigitalOcean · 128 peers · 140 ms deadline","",
"Curvature-guided scheduling delivered the highest mean share on time on all three deployments. The gain over the independent delay-aware scheduler ranged from 7.03 to 7.93 percentage points. Guided scheduling also led at 200 ms and at the end of observation in each deployment. These results support transfer of the fitted schedules to replacement machines on these routes. They do not establish a universal law.","",
"## On-time delivery","",
"Each matched block uses the same intended topology for all four schedules. Each trial counts 800 publications to 127 eligible recipients each. Missing deliveries count as failures. Percentages below average over complete blocks within each deployment.","",
"| Fleet | Blocks | Ordinary | Grouped | Delay-aware | Guided |",
"|---|---:|---:|---:|---:|---:|"]
for k,f in r['fleets'].items():
    geo=f['geography_descriptive']
    lines.append(f"| {k} | {f['strict_complete']} | "+" | ".join(f"{geo['all_routes'][u]['by140_pct']:.2f}%" for u in controls)+" |")
    for group,arms in geo.items():
        for u,x in arms.items():
            routes.append(dict(fleet=k,group=group,policy=u,**x))
    for x in f['comparisons']:
        metrics.append(dict(fleet=k,control=x['control'],blocks=f['strict_complete'],**{a:v for a,v in x.items() if a not in ('control','paired_counts','clock_pp','bootstrap95_pp')},ci_low=x['bootstrap95_pp'][0],ci_high=x['bootstrap95_pp'][1],clock_low=x['clock_pp'][0],clock_high=x['clock_pp'][1]))
lines+=["","## Matched differences","",
"Each difference is guided minus the comparison schedule in percentage points. Wins count matched topologies with strictly more timely deliveries. There were no ties.","",
"| Fleet | Comparison | Gain | Wins | 95% interval | Clock sensitivity | Adjusted p |","|---|---|---:|---:|---:|---:|---:|"]
for x in metrics:
    lines.append(f"| {x['fleet']} | {controls[x['control']]} | +{x['mean_gain_pp']:.2f} | {x['wins']}/{x['blocks']} | {x['ci_low']:.2f} to {x['ci_high']:.2f} | {x['clock_low']:.2f} to {x['clock_high']:.2f} | {x['holm_p']:.4g} |")
lines+=["","The tests use exact two-sided sign flips on paired counts, with Holm correction over three comparisons within each fleet. The marginal intervals resample whole networks 10,000 times with seed 60121427. The clock range allows ±8 ms for cross-worker timing. Every lower bound remains positive. The split into three fleets followed infrastructure failures, so these are separate analyses under the amended design. No pooled test was performed. The original single-deployment, 60-block test was not completed.","",
"## Longer routes","",
"Singapore-to-other-region and other-region-to-Singapore traffic accounts for 38,400 of 101,600 opportunities per trial. Endpoint regions describe the source and receiver, regardless of intermediate hops. All figures below are descriptive.","",
"| Fleet | Singapore cross-region, guided at 140 ms | Delay-aware at 140 ms | Guided at 200 ms | Guided by end |","|---|---:|---:|---:|---:|"]
for k,f in r['fleets'].items():
    g=f['geography_descriptive']['singapore_cross']
    h=g['curvature_guided']
    lines.append(f"| {k} | {h['by140_pct']:.2f}% | {g['delay_aware']['by140_pct']:.2f}% | {h['by200_pct']:.2f}% | {h['observed_pct']:.2f}% |")
lines+=["","## Execution record","",
"Each fleet used two dedicated c-4 VMs in each of San Francisco, New York, Singapore and London. WireGuard connected all 28 pairs. The workload had 16 publishers, 512-byte payloads, a 400 ms period, 40 sends per second in aggregate and a capacity of one message per 20 ms receiver window. The first fleet passed three readiness and nine calibration trials. Training used 450 periods. Schedules were frozen before the comparisons and reused unchanged on both replacement fleets. Each fleet ran different assigned blocks. Replacement fleets passed network and clock preflight without fresh training.","",
"Of 252 planned assignments, 247 passed and were verified against 1,976 worker logs. The 247 include 12 setup and training trials, 228 comparison trials in 57 complete blocks, and seven valid trials in excluded blocks. Three further attempts were interrupted. The two unstarted trials belonged to the final excluded block. No trial was repeated.","",
"- Orders 77–80 were excluded. The laptop entered standby during order 80, leaving a manifest without worker logs.",
"- Orders 181–184 were excluded. Three workers started clock sampling late at order 183. Order 184 ran on fleet C and was excluded with its block.",
"- Orders 249–252 were excluded. At order 250 one worker began sampling 0.882 seconds late. Automatic cleanup ended collection before 251 and 252.",
"",
"Interruptions may select for better network conditions. Results are conditional on the tested placements, workload, calibration and complete blocks. Hardware and route changes prevent attributing differences between fleets to any one factor.","",
"## Cost and audit","",
"All study VMs and their temporary SSH key were removed after each deployment. Temporary OAuth access was revoked and the old token returned HTTP 401. The conservative estimate is $5.71 before tax, including a $4.30 reserve for earlier costs and charging all measured final-fleet outbound traffic at $0.01/GiB. This includes startup recovery. Actual billing and transfer allowances may differ. Cleanup estimates in results.json are cumulative snapshots and must not be added together.","",
"Run `python verify.py` in the extracted folder to verify file hashes, block membership, paired differences and tests. The trial audit covers all 252 orders. The plan folder records the untouched initial design. The schedules file lists the phase offsets in milliseconds. File hashes identify the raw evidence retained locally. The archive omits raw logs, machine addresses and access material.",""]
(out/"Report.md").write_text("\n".join(lines),encoding="utf-8")
table("routes.csv",routes)
table("comparisons.csv",metrics)
files=['Report.md','verify.py','results.json','trials-audit.csv','routes.csv','comparisons.csv','schedules.json','hashes.csv','cleanup.json']
(out/'plan').mkdir(exist_ok=True)
for name in ["design.json","protocol.json","trials.csv","SHA256.json","budget.json"]:
    shutil.copyfile(w/'study'/'plan'/name,out/'plan'/name)
    files.append('plan/'+name)
save("SHA256.json",{f:sha(out/f) for f in files})
subprocess.run([sys.executable,str(out/'verify.py')],check=True)
path=w/'GossipSub-Singapore-results.zip'
with zipfile.ZipFile(path,"w",compression=zipfile.ZIP_DEFLATED) as z:
    for f in files+["SHA256.json"]:z.write(out/f,f)
with zipfile.ZipFile(path) as z:assert z.testzip() is None
print(path,path.stat().st_size)
