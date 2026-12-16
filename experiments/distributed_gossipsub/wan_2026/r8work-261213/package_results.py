from pathlib import Path
import json,csv,zipfile,hashlib,shutil
p=Path("results")
def load(x):
    with (p/(x+'.csv')).open() as f:return list(csv.DictReader(f))
html="""<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport content="width=device-width, initial-scale=1"><title>GossipSub | Four-region results</title>
<style>
*{box-sizing:border-box}body{font:16px/1.5 system-ui;color:#142c3c;background:#f2f5f4;margin:0}main{max-width:930px;margin:auto;padding:36px 20px}h1{font:600 clamp(29px,4vw,43px)/1.12 Georgia;letter-spacing:-.8px;margin:12px 0}small{color:#116655;letter-spacing:1.5px;font-weight:700}h2{font-size:19px;margin:4px 0 12px}section{padding:22px 24px;margin:20px 0;background:white;border:1px solid #dae3df;border-radius:12px}label{font-size:14px;font-weight:600;display:inline-block;margin:7px 14px 5px 0}select{display:block;margin-top:5px;padding:9px 12px;font:inherit;color:inherit;border:1px solid #b2c5c1;border-radius:6px;background:white}#caption,footer{font-size:14px;color:#41596a}.track{background:#edf2f3;height:14px;border-radius:3px;overflow:hidden}.track div{background:#738ba3;height:100%}.guided .track div{background:#007d67}.bar{display:grid;grid-template-columns:150px 1fr 75px;align-items:center;gap:12px;margin:13px 0;font-size:15px}.guided{color:#006451;font-weight:700}b,td{text-align:right;font-variant-numeric:tabular-nums}table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:9px 6px;border-bottom:1px solid #e7eced;text-align:right}td:first-child,th:first-child{text-align:left}th{color:#456;font-size:13px}.wrap{overflow:auto}p{margin:9px 0}footer{padding:4px 0} @media(max-width:550px){section{padding:14px}.bar{grid-template-columns:92px 1fr 60px;gap:8px;font-size:13px}}
</style><main>
<small>GOSSIPSUB &nbsp; / &nbsp; 13 DEC 2026 &nbsp; / &nbsp; FOUR REGIONS</small>
<h1>Scheduling under network contention</h1>
<p>At 128 peers and one admission per window, guided scheduling delivered <strong>94.15%</strong> on time. It gained <strong>15.48 percentage points</strong> over ordinary staggering. The smaller gains over grouped and delay-aware scheduling remain inconclusive.</p>
<section><h2>Explore delivery within 140 ms</h2>
<label>Peers<select id=n><option>32</option><option>64</option><option selected>128</option></select></label>
<label>Admissions per 20 ms<select id=k></select></label>
<label>Timing criteria<select id=sample><option value=shared>Shared CPU</option><option value=strict>Strict per worker</option></select></label>
<div aria-live=polite><p id=caption></p><div id=bars></div>
<div class=wrap><table><thead><tr><th>Control</th><th>Guided gain (pp)</th><th>Wins</th><th>Exact p</th><th>Holm p</th></tr></thead><tbody id=pairs></tbody></table></div>
<p id=note></p></div></section>
<section><h2>What passed the checks?</h2>
<p>809 trials attempted · 797 eligible · 103 of 110 complete matched blocks. Each block includes all seven schedules on the same intended graph. Twelve trials were incomplete or failed checks. No measured trials were repeated.</p>
<p>After trial 6, the shared-CPU analysis kept pooled publication timing and clock checks, recording per-worker errors as flags. The original strict criteria retained 68 blocks, including only two for the primary test. That subset is descriptive.</p>
<p>Eight shared VMs communicated over WireGuard in San Francisco, New York, Toronto and London. Schedules were fitted at 32 peers and frozen before comparisons.</p></section>
<footer>Exact paired sign-flip tests. Holm correction covers the three primary shared-CPU comparisons at 128 peers and capacity one. Other comparisons are exploratory. All percentages count eligible receiver deliveries. Missing deliveries are late.</footer>
</main>
<script>
const data=DELIVERY, tests=TESTS, el=id=>document.getElementById(id), labels={curvature_guided:'Guided',staggered:'Ordinary',grouped_staggered:'Grouped',delay_aware:'Delay-aware',regular:'Random periodic',synchronized:'Synchronized',bursty:'Bursty'};
function render(){
 const n=el('n').value, sample=el('sample').value, k=el('k'), old=k.value||'1';
 const avail=data.filter(x=>x.peers===n&&x.sample===sample);
 k.replaceChildren(...avail.map(x=>new Option(x.capacity==='0'?'Unlimited':x.capacity,x.capacity)));
 k.value=avail.some(x=>x.capacity===old)?old:'1';
 const d=avail.find(x=>x.capacity===k.value);
 el('caption').textContent=d.blocks+' complete matched blocks out of 10. Bars span 0–100%.';
 el('bars').innerHTML=Object.entries(labels).map(([key,label])=>'<div class="bar '+(key==='curvature_guided'?'guided':'')+'"><span>'+label+'</span><div class=track><div style="width:'+d[key]+'%"></div></div><b>'+Number(d[key]).toFixed(2)+'%</b></div>').join('');
 el('pairs').innerHTML=tests.filter(x=>x.peers===n&&x.sample===sample&&x.capacity===k.value).map(x=>'<tr><td>'+labels[x.competitor]+'</td><td>'+Number(x.gain_pp).toFixed(3)+'</td><td>'+x.wins+'/'+x.blocks+'</td><td>'+Number(x.sign_flip_p).toFixed(4)+'</td><td>'+(x.holm_p?Number(x.holm_p).toFixed(4):'—')+'</td></tr>').join('');
 el('note').textContent=sample==='strict'?'Strict sensitivity analysis. Small samples limit interpretation.':(n==='128'&&k.value==='1'?'Only the comparison with ordinary staggering cleared the adjusted 5% threshold.':'Secondary comparison. Positive values favor guided scheduling.');
}
document.querySelectorAll('select').forEach(s=>s.onchange=render);render();
</script></html>"""
(p/'report.html').write_text(html.replace('DELIVERY',json.dumps(load('delivery'))).replace('TESTS',json.dumps(load('comparisons'))),encoding='utf-8')
checks={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in p.iterdir() if x.name!='SHA256.json'}
(p/'SHA256.json').write_text(json.dumps(checks,indent=2))
dest=Path('../GossipSub-809-results-261213.zip')
with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for x in p.iterdir():z.write(x,x.name)
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None
    assert all(hashlib.sha256(z.read(k)).hexdigest()==v for k,v in checks.items())
    print(dest.resolve(),z.namelist(),dest.stat().st_size)
