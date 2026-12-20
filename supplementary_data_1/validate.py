"""Audit every workbook value against the CSVs and reconcile the publication counts."""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import re, math, hashlib
import pandas as pd
import numpy as np
from pack import matrices

book=Path('Supplementary_Data_1_Temporal_Network_Atlas.xlsx')
def number(s):
    n=0
    for a in s:n=26*n+ord(a)-64
    return n
def address(x):return x.get('r')
def checkbook():
    links=0
    with ZipFile(book) as z:
        assert z.testzip() is None
        root=ET.fromstring(z.read('xl/workbook.xml'))
        names=[i.get('name') for i in root.findall('.//{*}sheet')]
        assert len(names)==1+len(list(matrices())) and names[0]=='00_Overview'
        assert all(int(v.get('activeTab',0))==0 for v in root.findall('.//{*}workbookView'))
        for i,(n,data) in enumerate([('00_Overview',None),*matrices()],1):
            assert n==names[i-1]
            doc=ET.fromstring(z.read('xl/worksheets/sheet%d.xml'%i))
            pane=doc.find('.//{*}pane')
            assert pane.get('state')=='frozen' and pane.get('ySplit')=='1'
            rows=doc.findall('.//{*}sheetData/{*}row')
            assert not doc.findall('.//{*}c[@t="e"]')
            if i==1:
                cells={address(x):x.findtext('{*}v') for x in doc.findall('.//{*}c')}
                assert [int(cells[j]) for j in ['B5','B7','B9','B14']]==[1541,289,5818356287,387]
                assert 'Aurélien Pélissier' in cells['B1']
                continue
            tbl=ET.fromstring(z.read('xl/tables/table%d.xml'%(i-1)))
            assert tbl.find('{*}autoFilter').get('ref')==tbl.get('ref')
            assert [a.get('name') for a in tbl.findall('.//{*}tableColumn')]==data[0]
            assert len(rows)==len(data)
            for j,(row,expected) in enumerate(zip(rows,data),1):
                seen=[None]*len(expected)
                for cell in row.findall('{*}c'):
                    name=address(cell)
                    idx=number(re.match('[A-Z]+',name)[0])-1
                    v=cell.findtext('{*}v')
                    formula=cell.findtext('{*}f')
                    if formula:
                        match=re.fullmatch(r'HYPERLINK\("([^"]+)","([^"]+)"\)',formula)
                        assert match and match[2]==v and match[1].startswith(('http://','https://')),(n,name,formula,v)
                        seen[idx]=match[1]
                        links+=1
                    elif v is not None:
                        kind=cell.get('t','n')
                        seen[idx]=float(v) if kind=='n' else (v=='1' if kind=='b' else v)
                for q,(a,b) in enumerate(zip(seen,expected)):
                    assert a==b or (isinstance(a,float) and isinstance(b,(float,int)) and math.isclose(a,b,abs_tol=1e-14,rel_tol=1e-13)),(n,j,q,str(a)[:100],str(b)[:100])
            print(n,'verified')
    return links

links=checkbook()
def read(n):
    return pd.read_csv(n+'.csv',low_memory=False)

a,c,f,n,e,l,d=[read(s) for s in ['source_archives','complete_catalogue','source_families','characterized_networks','analysis_eligibility','licences_and_permissions','data_dictionary']]
for frame,key in [(a,'archive_id'),(c,'record_id'),(f,'family_id'),(n,'network_id'),(l,'license_id'),(l,'record_id')]:
    assert frame[key].is_unique and frame[key].notna().all()
assert not d.duplicated(['sheet_name','column_name']).any()
assert len(a)==140 and len(c)==1541 and len(f)==289 and len(n)==387 and len(e)==676
assert set(a.archive_id)==set(c.archive_id) and set(l.record_id)==set(c.record_id)
assert set(n.family_id)<=set(f.family_id) and set(n.record_id)<=set(c.record_id)
assert c.event_contribution.sum()==f.event_contribution.sum()==5818356287
assert read("inventory").nonredundant.tolist()==[4701806327,5818356287,6032923685]
swarm="dryad:byzantine-robot-swarm"
record=c.loc[c.record_id==swarm].squeeze()
network=n.loc[n.record_id==swarm].squeeze()
assert record.events==record.reviewed_events==record.event_contribution==network.verified_events==147018
assert record.nodes==record.reviewed_nodes==network.verified_nodes==840
assert f.loc[f.family_id==swarm,"event_contribution"].item()==147018
assert c.event_contribution.gt(0).sum()==370
coverage_path=Path("../docs/atlas_v1.3/EVENT_COVERAGE.csv")
if coverage_path.exists():
    event_access=pd.read_csv(coverage_path,low_memory=False).set_index("record_id")
    assert event_access.index.is_unique
    assert set(c.record_id)==set(event_access.index)
    assert (event_access.loc[c.record_id,"verified_elapsed_contribution"].to_numpy()==c.event_contribution.fillna(0).to_numpy()).all()
    assert (event_access.deposited_elapsed_contribution+event_access.provider_elapsed_contribution==event_access.verified_elapsed_contribution).all()
assert f.available_streams.sum()==402 and f.available_streams.gt(0).sum()==181
assert e.individual_clock.eq(True).sum()==158 and e.marginal_waiting.eq(True).sum()==172
assert e.spreading_status.value_counts().to_dict()=={'evaluated':354,'statistically_ineligible':22,'incompatible_event_representation':11}
assert n[n.record_id.duplicated()].record_id.tolist()==['sociopatterns:high-school-dynamic-contact-networks']
z=e.query("unit=='Network'").set_index('network_id').loc[n.network_id]
cover=read('analysis_coverage').set_index('analysis')
for col,total,nfamily in [('structural',387,174),('primary_propensity',177,103),('strict_propensity',125,88),('multiplicity',354,154),('spreading',354,154),('four_horizons',354,154),('eight_horizons',73,68),('robustness',353,163)]:
    key=col+'_weight'
    ok=n[key].notna()
    assert np.array_equal(z[col].eq(True),ok)
    if col!='structural':assert np.array_equal(n[col],ok)
    g=n[ok].groupby('family_id')[key].sum()
    assert ok.sum()==total and len(g)==nfamily and np.allclose(g,1),col
    if col in cover.index:
        assert tuple(cover.loc[col,['networks','families']])==(total,nfamily)
assert n.four_horizons.eq(n.spreading).all()
assert not z.horizon_reason.eq('timeout_during_ladder').any()
audit=read('propensity_audit').set_index('network_id').loc[n.network_id]
models=read('propensity_results')
assert len(audit)==387 and audit.index.is_unique and np.array_equal(n.primary_propensity,audit.primary_propensity)
eligible=audit.rolling_conservative
assert eligible.eq((audit.rolling_periods>=2)&(audit.rolling_coverage>=.005)&(audit.rolling_eligible>=50)&(audit.rolling_timestamps>=20)).all()
assert eligible.sum()==220 and (eligible&~audit.primary_propensity).sum()==46 and (~eligible&audit.primary_propensity).sum()==3
assert audit.rolling_weight.notna().equals(eligible)
assert np.allclose(audit[eligible].groupby('family_id').rolling_weight.sum(),1)
assert audit[eligible].family_id.nunique()==106
assert np.allclose(models[['multiplicative','additive','inconclusive']].sum(axis=1),1)
assert models[['multiplicative_n','additive_n','inconclusive_n']].sum(axis=1).eq(models.n).all()
for unit,col in [('timestamp','rolling_label'),('block','rolling_block_label')]:
    row=models.query("panel=='rolling' and uncertainty==@unit").iloc[0]
    for label in ['multiplicative','additive','inconclusive']:
        assert np.isclose(row[label],audit[eligible][col].eq(label).groupby(audit.family_id).mean().mean())
recovery=read('horizon_recovery').set_index('network_id')
cells=read('horizon_settings')
assert len(recovery)==23 and recovery.after.ge(4).all()
assert recovery.index.is_unique and len(cells)==184 and not cells.duplicated(['network_id','D_over_mu']).any()
assert cells.outcome.value_counts().to_dict()==dict(evaluated=86,retained=50,insufficient_span=41,statistically_ineligible=7)
assert np.array_equal(recovery.after, z.loc[recovery.index,'horizons_evaluated'])
assert np.array_equal(recovery.evaluated_multiples,z.loc[recovery.index,'evaluated_multiples'])
assert recovery.before.add(recovery.added).eq(recovery.after).all()
assert cells.groupby('network_id').delta_mc.count().eq(recovery.after).all()
assert cells.delta_mc.notna().eq(cells.outcome.isin(['evaluated','retained'])).all()
grid=pd.read_csv('../data/atlas_consolidated/trajectory_grid.csv')
assert grid.dataset_id.nunique()==354 and grid.has_all_8_horizons.sum()==73*8
key=n.record_id.mask(n.record_id.eq('sociopatterns:high-school-dynamic-contact-networks'),n.network_id)
counts=pd.Series(z.horizons_evaluated.to_numpy(),index=key)
assert grid.groupby('dataset_id').size().eq(counts.loc[key[n.four_horizons]]).all()
sources=read('trajectory_sources')
assert len(sources)==7 and set(sources.link_to_catalogue)<=set(c.record_id)
assert len(read('encounter_reconstruction'))==5 and len(read('observation_sensitivity'))==144
assert len(read('behavioural_validation'))==57
ac=read('airport_check')
assert len(ac)==5 and ac.status.eq('evaluated').sum()==4 and ac.certified_sign.fillna(0).eq(0).all()
assert links==8207
for filename in Path('.').glob('*.csv'):
    raw=filename.read_text(encoding='utf8')
    assert not re.search(r'(?i)(?:[A-Z]:\\Users\\|/home/|/Users/|[?&](?:token|api_key|password)=|BEGIN .*PRIVATE KEY)',raw)
print("All 25 tables, cohort weights and",links,"hyperlink targets verified.")
print("SHA-256",hashlib.sha256(book.read_bytes()).hexdigest())
