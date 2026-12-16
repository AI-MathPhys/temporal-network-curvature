"""HTML view of the paired CSV files and the two frozen schedules."""
from cal2 import *
import html
def table(group):
    label='grouped' if group else 'staggered'
    title='City-grouped staggering' if group else 'Ordinary staggering'
    prefix='grouped_' if group else ''
    with (root/(prefix+'pairs_passed.csv')).open() as f:
        rows=list(csv.DictReader(f))
    summary=read(root/(prefix+'analysis.json'))['primary']
    peak=max(abs(float(r[k])) for r in rows for k in ('upper','lower'))
    width=math.ceil(peak*10)/10
    def row(r):
        v=float(r['delta'])
        first='Guided' if r['first']=='curvature_guided' else 'Control'
        a,b=[float(r[key]) for key in ('lower','upper')]
        return f"""<tr><th>{int(r['rep'])+1:02d}</th><td>{first}</td><td>{float(r[label]):.3f}%</td><td>{float(r['guided']):.3f}%</td><td>{v:+.3f}</td><td>{a:+.3f} to {b:+.3f}</td>
        <td class="bar"><div class="track"><span style="left:{50+min(0,v)*50/width}%;width:{abs(v)*50/width}%;background:{'#00765c' if v>=0 else '#b04221'}"></span></div></td></tr>"""
    return f"""<section><small>{'02 &nbsp; / &nbsp; ADDITIONAL EXPLORATORY CONTROL' if group else '01 &nbsp; / &nbsp; PLANNED COMPARISON'}</small>
    <h2>{title}</h2>
    <p>{'Each city publishes eight times in a row. A 15 ms rotation was selected on training data after the main comparison began.' if group else 'Publishers alternate cities every 25 ms. This was the original baseline used to select the validation window.'}</p>
    <div class="stats"><div>Control<strong>{summary[label]:.3f}%</strong></div><div>Guided<strong>{summary['guided']:.3f}%</strong></div>
    <div>Mean gain<strong>{summary['delta']:+.3f} pp</strong></div><div>Guided wins<strong>{summary['wins']} / {summary['n']}</strong></div></div>
    <details open><summary>Matched trials · bars range from −{width:g} to +{width:g} pp</summary>
    <div style="overflow:auto"><table><thead><tr><th>Pair</th><th>First</th><th>Control</th><th>Guided</th><th>Gain (pp)</th><th>Clock bounds (pp)</th><th>Gain around zero</th></tr></thead>
    <tbody>{''.join(row(r) for r in rows)}</tbody></table></div></details>
    <p>Mean gain under the clock allowance was {summary['lower']:+.3f} to {summary['upper']:+.3f} percentage points. The paired two-sided randomization p-value was {summary['p_two_sided']:.5f}.</p></section>"""
def timeline():
    text=''
    for title,ph in [('Ordinary',list(range(0,400,25))),('Grouped',read(root/'grouped_lock.json')['arms']['grouped_staggered']),('Guided',read(root/'phases.json')['fit']['phases_ms'])]:
        dots=''.join(f'<i title="Publisher {i}, {p} ms" style="left:{p/4}%;top:{5+19*(i%2)}px;background:{"#2352ad" if i%2==0 else "#ae5011"}"></i>' for i,p in enumerate(ph))
        text+=f'<div class="line">{title}<div class="ruler">{dots}</div></div>'
    return text
out="""<!DOCTYPE html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>GossipSub · Two-city calibration</title><style>
*{box-sizing:border-box} body{margin:0 auto;background:#f0f4f8;color:#162c40;max-width:1040px;padding:3vw;font:16px/1.55 system-ui;font-variant-numeric:tabular-nums}
section,header{background:white;border:1px solid #dce6eb;margin:20px 0;padding:clamp(18px,3vw,34px);border-radius:14px}
h1,h2{line-height:1.2;letter-spacing:-.035em;margin:12px 0}h1{font-size:clamp(28px,4vw,43px)}h2{font-size:27px}p{max-width:82ch;margin:12px 0 4px}small{font-weight:700;color:#016d5d;letter-spacing:.09em}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:16px;margin:22px 0;padding:16px;background:#eff6f6;border-radius:10px}
strong{display:block;color:#005848;font-size:23px}summary{cursor:pointer;font-weight:600;margin:12px 0}
table{width:100%;font-size:14px;border-collapse:collapse;text-align:right;white-space:nowrap}td,th{padding:7px;border-bottom:1px solid #dae3eb}
tbody tr:hover{background:#eaf4fc}.bar{width:22%;min-width:148px}.track{background:linear-gradient(90deg,#eaf0f5 49.5%,#6e8699 49.5%,#6e8699 50.5%,#eaf0f5 50.5%);height:14px;position:relative}span{position:absolute;height:100%}
.line{display:grid;grid-template-columns:90px auto;align-items:center;margin:12px 0}.ruler{height:40px;position:relative;background:repeating-linear-gradient(90deg,#d4e0e7 0,#d4e0e7 1px,#f7f9fa 1px,#f7f9fa 5%)}i{display:block;position:absolute;border-radius:50%;width:10px;height:10px;transform:translateX(-50%)}
</style><header><small>GOSSIPSUB &nbsp; / &nbsp; 13 DEC 2026 &nbsp; / &nbsp; EXPLORATORY</small>
<h1>How much does the publishing order matter?</h1><p>Delivery within 140 ms across San Francisco and New York. Each run covered 800 messages and 24,800 potential deliveries. The same guided schedule was tested against two controls on separate sets of ten topologies.</p>
<h2>One 400 ms publishing cycle</h2><p><b style="color:#2352ad">San Francisco</b> above and <b style="color:#ae5011">New York</b> below. Each division represents a 20 ms validation window. Hover over a dot for the publisher and start time.</p>"""+timeline()+"""</header>"""+table(False)+table(True)+"""<footer>Each gain equals guided minus control. The two panels use different bar scales. Clock bounds apply a ±8 ms allowance to cross-site deliveries. They describe timing uncertainty, not sampling variation. The exploratory comparisons share one VM pair and one receiver configuration. The grouped control was added after inspecting early results.</footer></html>"""
(root/'comparison.html').write_text(out,encoding='utf-8')
