import {execFileSync} from 'node:child_process';
import {rename,rm,writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
const {Workbook,SpreadsheetFile}=await import(process.env.ARTIFACT_MODULE || '@oai/artifact-tool');
const tables=JSON.parse(execFileSync(process.env.PYTHON||'python',['pack.py'],{maxBuffer:20000000,encoding:'utf8'}));
const book=Workbook.create(), overview=book.worksheets.add('00_Overview');
const navy='#14334C', teal='#006F70', amber='#854714', ink='#193953';
const pencil={name:'Calibri',size:11,color:ink};
const letter=i=>i<26?String.fromCharCode(i+65):letter(Math.floor(i/26)-1)+letter(i%26);
const hyperlink=(url,label)=>'=HYPERLINK("'+url.replaceAll('"','""')+'","'+label.replaceAll('"','""')+'")';
const styleHeader=(r,bg)=>{r.format={fill:bg,font:{name:'Calibri',size:11,bold:true,color:'#FFFFFF'},horizontalAlignment:'center',verticalAlignment:'center',wrapText:true};};
let countLinks=0;
for(const [name,rows] of Object.entries(tables)){
 const sh=book.worksheets.add(name),head=rows[0],nr=rows.length,nc=head.length;
 const end=letter(nc-1),area='A1:'+end+nr, body=sh.getRange('A2:'+end+nr);
 sh.showGridLines=false;
 const range=sh.getRange(area);
 range.values=rows;
 const tab=sh.tables.add(area,true,'Atlas'+name.slice(3).replaceAll('_',''));
 tab.style='TableStyleLight9';
 tab.showFilterButton=true;
 body.format.font=pencil;
 body.format.verticalAlignment='center';
 body.format.wrapText=true;
 const heights=Array(nr).fill(32);
 for(let j=0;j<nc;j++){
  const k=head[j],c=letter(j),rg=sh.getRange(c+'2:'+c+nr),values=rows.slice(1).map(r=>r[j]);
  const links=values.filter(v=>typeof v==='string'&&/^https?:\/\/\S+$/i.test(v));
  const nums=values.some(v=>typeof v==='number'),flags=values.some(v=>typeof v==='boolean');
  const width=links.length?29:nums||flags?Math.max(17,Math.ceil(k.length*.88)+3):
    Math.max(23,Math.min(64,Math.max(...values.map(v=>String(v??'').length))*.95+4),Math.min(38,k.length+4));
  sh.getRange(c+'1').format.columnWidth=width;
  if(links.length && !values.some(v=>v&&!/^https?:\/\/\S+$/i.test(v))){
   if(values.some(v=>v&&!/^https?:\/\/\S+$/i.test(v)))throw Error('Mixed link values '+k);
   countLinks+=links.length;
   const formulas=values.map(v=>[v?hyperlink(v,v.startsWith('https://doi.org/')?v.slice(16):new URL(v).hostname):null]);
   rg.formulas=formulas;
   rg.format.font={...pencil,color:'#075E9C',underline:'single'};
  }else if(nums){
   const share=(name.startsWith('23_')&&['multiplicative','additive','inconclusive','lo','hi'].includes(k))||k==='rolling_coverage';
   rg.setNumberFormat(share?'0.00%':values.every(v=>v==null||Number.isInteger(v))?'#,##0':name.startsWith('22_')?'0.000000':'0.0000');
  }else if(flags){rg.format.horizontalAlignment='center';}
  if(Number(name.slice(0,2))>=21&&['unit','evaluated_multiples','outcome','obs_regime','cert_outcome'].includes(k))rg.format.horizontalAlignment='center';
  if(j===0||k==='unit')rg.format.font={...pencil,bold:true,color:teal};
  if(k==='distribution_decision'||k==='spreading_status'||k==='accounting_reason')rg.format.font={...pencil,bold:true,color:amber};
  values.forEach((v,i)=>{
   if(typeof v!=='string')return;
   const len=links.length?(v.startsWith('https://doi.org/')?v.length-16:new URL(v).hostname.length):v.length;
   heights[i+1]=Math.max(heights[i+1],Math.min(195,16*Math.ceil(len/(width*.79))+6));
  });
 }
 for(let i=1,j;i<nr;i=j){
   for(j=i+1;j<nr&&heights[j]===heights[i];j++);
   sh.getRange('A'+(i+1)+':A'+j).format.rowHeight=heights[i];
 }
 const hdr=sh.getRange('A1:'+end+'1');
 styleHeader(hdr,name.startsWith('06')?amber:navy);
 hdr.format.rowHeight=49;
 sh.freezePanes.freezeRows(1);
 console.log(name,nr-1,nc);
}
const t=tables['02_Complete_Catalogue'],ec=letter(t[0].indexOf('event_contribution'));
const info=[
 ['Temporal Network Atlas','Supplementary Data 1   /   Aurélien Pélissier'],
 ['Manuscript','A curvature principle governs spreading in temporal networks'],
 ['Version guide','Sheets 02, 03 and 15 use the verified elapsed-time inventory. Sheets 08–15 document the corrections and expansion. See the release guide for access by source.'],
 ['01    Scope','Start with source records. Use families for comparisons across studies.'],
 ['Master records',"=COUNTA('02_Complete_Catalogue'!A2:A"+t.length+")"],
 ['Source archives','136 archive labels supply 1,537 resource records. Four additional sources supply separate benchmarks. An archive label identifies a collection and can share a host with other labels.'],
 ['Canonical families',"=COUNTA('03_Source_Families'!A2:A"+tables['03_Source_Families'].length+")"],
 ['Observation units','A record is one catalogue entry. Mirrors and projections can describe the same observation. A family groups observations from one study or platform, including language editions and experimental replicates.'],
 ['Nonredundant events',"=SUM('02_Complete_Catalogue'!"+ec+"2:"+ec+t.length+")"],
 ['Accounting','Exclude the composite, take the largest count per mirror group, then retain only the largest group for Amazon reviews and Stack Exchange separately. External corpora do not contribute. Missing counts add zero.'],
 ['02    Reading the tables','Use the filters in the first row of each table. Blank values are never evidence of permission.'],
 ['01   /   02    Sources','Join the archive and complete catalogue tables by archive_id. Use record_id to trace a result to the source URL, reference and licence entry.'],
 ['03    Families','Use family_id for the study representative, waiting-time law and individual clock estimates. The composite is kept only in the catalogue and rights registry.'],
 ['04    Characterized',"=COUNTA('04_Characterized_Networks'!A2:A"+tables['04_Characterized_Networks'].length+")"],
 ['Figure 1','The 387 observations belong to 174 families. F1–F8 describe timing and I1–I9 describe structure. UMAP coordinates and region labels summarize patterns in this sample.'],
 ['05    Eligibility','Filter unit to Network or Family before counting. Each cohort has its own support requirements. Eligible networks share weight one within each family. All 354 eligible primary spreading observations were evaluated.'],
 ['06    Permissions','Join license_id to the registry. The release label records the original classification. Follow the provider link to check terms. Unclear means that permission has not been established.'],
 ['07    Dictionary','Look up the exact column name for its definition, unit and missing-value convention. Blanks denote unavailable or inapplicable values. Zero counts and false indicators are explicit.'],
 ['03    Reuse','Inclusion in the Atlas does not grant permission to redistribute data.'],
 ['Rights review','No event arrays accompany this supplement. Check the licensing audit before public distribution. Conditional grants may require attribution, noncommercial use or sharing adaptations under the same terms.'],
 ['Citation','Cite Pélissier, the manuscript and the versioned Temporal Network Atlas. Credit each original dataset and its associated publications and retain required notices.'],
 ['Atlas concept DOI',hyperlink('https://doi.org/10.5281/zenodo.25033849','10.5281/zenodo.25033849')],
 ['Release guide',hyperlink('https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/docs/atlas_v1.1','Temporal Network Atlas v1.1.0   /   files, credits and access')],
 ['Analysis repository',hyperlink('https://github.com/AI-MathPhys/temporal-network-curvature','AI-MathPhys / temporal-network-curvature')],
 ['Evidence reviewed','19 December 2026'],
 ['04    Expansion review','Use record_id and license_id to join the new evidence to sheet 06. Consult the release coverage and credits files before reusing event data.'],
 ['08–10    Sources','Ten source records across seven archives. Check 09 for importer repairs and 10 for revised terms and exclusions.'],
 ['11    Recovery','Computational gaps in the original cohort. All settings keep the original sample, event budget and transmission model.'],
 ['12–13    Expansion','New sources, one alternate flow view and corrected observations. The two school years belong to one family. Of the MAWI views only packets enter totals.'],
 ['14    Accuracy','Each family has equal total weight. Compare the frozen baseline, the completed original cohort and the corrected expanded panel separately.'],
 ['15    Inventory','All rows use 147,018 verified Dryad swarm events. The final row also counts successful SOL transfers on a slot clock.'],
 ['05    Trajectory studies','The observations below are analysed separately. Do not add their event counts to the main inventory.'],
 ['16    Trajectory sources','Study identifiers, released observations, clocks, permissions and reasons for separate treatment. PRC and the airport study share OpenSky provenance.'],
 ['17    Encounter rules','Entry, confirmation and separation rules. Repeats count events beyond the first in each occupied pair-window.'],
 ['18    Sensitivity','144 rule and window comparisons. Window lengths are expressed in seconds, minutes or frames as specified.'],
 ['19    Motion forecasts','Grouped held-out comparisons. Positive reductions mean lower prediction error. Estimates and intervals are fractions.'],
 ['20    Airport check','First-reception timestamps with standard Atlas pair spreading. Four settings have support. No direction is certified.'],
 ['06    Coverage audit','The original propensity analysis remains primary. The rolling tests assess how the result changes with additional time periods.'],
 ['21    Coverage','Compare counts by analysis unit. The timing analyses include three families outside the structural sample.'],
 ['22    Propensity audit','Filter primary_propensity to FALSE for the 210 exclusions. The rolling rule requires at least two periods with ten scored times each. Blank classifications indicate insufficient support.'],
 ['23    Model comparison','Each family receives equal total weight. The hybrid row keeps the original classifications and adds the rolling results for newly eligible observations.'],
 ['24    Horizon recovery','The original calculation timed out on 23 networks. Each retained its observed horizons and the same event budget.'],
 ['25    Horizon settings','Each of the 23 networks has eight rows. Only retained and evaluated settings have measurements. Unsupported settings remain blank.']
];
const o=overview,all=o.getRange('A1:B'+info.length);
o.showGridLines=false;
all.values=info.map(([a,b])=>[a,b.startsWith('=')?null:b]);
all.format={font:{...pencil,size:12},verticalAlignment:'center',wrapText:true};
o.getRange('A1').format.columnWidth=36;
o.getRange('B1').format.columnWidth=98;
o.getRange('A1:A'+info.length).format.font={...pencil,size:12,bold:true,color:teal};
info.forEach(([label,v],i)=>{
 const row=o.getRange('A'+(i+1)+':B'+(i+1)),cell=o.getRange('B'+(i+1));
 row.format.rowHeight=v.length>170?68:v.length>90?52:36;
 if(v.startsWith('=')){
  cell.formulas=[[v]];
  cell.format.horizontalAlignment='left';
  row.format.rowHeight=37;
  if(!v.includes('HYPERLINK')){
    cell.setNumberFormat('#,##0');
    cell.format.font={...pencil,bold:true,size:17,color:navy};
    row.format.fill='#E7F5F3';
  }else cell.format.font={...pencil,size:12,color:'#075E9C',underline:'single'};
 }
 if([0,3,10,18,25,31].includes(i)||label==='06    Coverage audit'){
  row.format.fill=i===0?navy:i===18?amber:teal;
  row.format.font={...pencil,bold:true,size:i===0?16:12,color:'#FFFFFF'};
  row.format.rowHeight=i===0?52:43;
 }
});
o.freezePanes.freezeRows(1);
book.recalculate();
console.log('links',countLinks, o.getRange('B9').values);
if(o.getRange('B9').values[0][0]!==5818370433)throw Error('Unexpected inventory total');
if(process.env.ATLAS_PREVIEW){
 const preview=await book.render({sheetName:'00_Overview',range:'A1:B'+info.length,format:'png',scale:.85});
 const extra=await book.render({sheetName:'17_Encounter_Reconstruction',range:'A1:I6',format:'png',scale:.8});
 await writeFile(process.env.ATLAS_PREVIEW+'.grid.png',new Uint8Array(await extra.arrayBuffer()));
 await writeFile(process.env.ATLAS_PREVIEW,new Uint8Array(await preview.arrayBuffer()));
 for (const [sheetName,rows] of Object.entries(tables)){
  if(Number(sheetName.slice(0,2))<21 && sheetName!=='15_Inventory')continue;
  const render=await book.render({sheetName,range:'A1:'+letter(Math.min(rows[0].length-1,7))+'6',format:'png',scale:1});
  await writeFile(process.env.ATLAS_PREVIEW+'.'+sheetName+'.png',new Uint8Array(await render.arrayBuffer()));
 }
}
const target='Supplementary_Data_1_Temporal_Network_Atlas.xlsx';
const temp=join(tmpdir(),'atlas-'+process.pid+'.xlsx');
const out=await SpreadsheetFile.exportXlsx(book);
await out.save(temp);
await rename(temp,target);
await rm(temp+'.inspect.ndjson',{force:true});
