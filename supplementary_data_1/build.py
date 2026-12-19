"""Materialize the Atlas supplement from a pinned checkout. No event arrays required."""
from pathlib import Path
import sys,json,hashlib,re,subprocess
from urllib.parse import urlsplit
import pandas as pd
import numpy as np
from rights import assess, SOC, DAY, UNKNOWN

ROOT=Path(sys.argv[1]).resolve()
PIN="57263138f4c6fd11c50e55843a709f628fd2bc29"
TEX="d1a6875fc7b405a81c297247cb2c6f0375d576ea"
assert subprocess.check_output(['git','-C',str(ROOT),'rev-parse','HEAD'],text=True).strip()==PIN
DATA=ROOT/'data'
def read(name,key='dataset_id'):
    a=pd.read_csv(DATA/(name+'.csv'),low_memory=False)
    if key:
        assert a[key].is_unique and a[key].notna().all()
        return a.set_index(key)
    return a
def col(a,s):return a[s.split()].copy()
def unique(a):return ' | '.join(sorted(set(str(x) for x in a.dropna() if x!='')))
def uid(prefix,s):return prefix+hashlib.sha256(s.encode()).hexdigest()[:9].upper()
def link(x):return 'https://doi.org/'+x if x else ''
def string(a):return a.fillna('').astype(str)
F='canonical_family_id'
M='mirror_dedup_family_id'
c=read('atlas_definitive_catalogue')
v=read('atlas_v1_catalogue_public')
meta=read('atlas_catalogue_metadata')
f=read('atlas_definitive_families',F)
m=read('val2_canonical_eligibility_matrix',F)
k=read('val4_individual_clocks_fig1b',F)
t=read('atlas_definitive_structural_descriptors',F)
e=read('atlas381_eligibility')
g=read('atlas381_group_propensity')
x=read('atlas381_crossovers')
r=read('atlas_definitive_rg_collapse_degk',None)
h=read('atlas381_horizon_ladder_curves',None)
obs=read('atlas381_observation_robustness',None)
sp=read('atlas381_spreading',None).query('is_primary == True').set_index('dataset_id')
mu=read('atlas381_multiplicity',None).query('D_over_mu == 10').set_index('dataset_id')
z=json.loads(Path('evidence/zenodo.json').read_text())
assert hashlib.sha256((DATA/'atlas_v1_catalogue_public.csv').read_bytes().replace(b'\r\n',b'\n')).hexdigest()==z['catalogue_sha256'] or hashlib.sha256((DATA/'atlas_v1_catalogue_public.csv').read_bytes()).hexdigest()==z['catalogue_sha256']
for n,doc in z['files'].items():
    members=doc['members']
    assert {'LICENSE.txt','MANIFEST.json','ATTRIBUTION.md'}<=set(members)
    assert sorted(v.loc[v.zenodo_bundle==n,'anonymized_shard_relpath'])==sorted(i for i in members if i.endswith('.npz'))
excluded=json.loads((DATA/'atlas_v1_restricted_datasets_manifest.json').read_text())['records']
assert {i['dataset_id'] for i in excluded}==set(v.index[v.anonymized_shard_relpath.isna()])
assert set(v.index)==set(c.index[~c.is_external_benchmark])==set(meta.index)
assert (c.loc[v.index,'repository']==v.repository).all()
assert set(f.index)==set(c.loc[~c.is_composite_bundle,F])==set(m.index)
assert (c.loc[f.primary_dataset_id,F].values==f.index).all()
assert (f.primary_dataset_id==m.loc[f.index,'primary_dataset_id']).all()
for u in (e,g,x,sp,mu,obs,h,k.reset_index().set_index('dataset_id'),t.reset_index().set_index('dataset_id')):
    assert (c.loc[u.index if 'dataset_id' not in u else u.dataset_id,F].values==u[F].values).all()
assert all(set(e.index)==set(u.index) for u in [g,x,sp,mu])
assert set(e.index)==set(read('val1_mirror_dedup_characterization').loc[e.index].index)
assert (sp.status.loc[e.index]==e.status_spreading_d10).all()
assert (mu.status.loc[e.index].eq('evaluated')==e.elig_multiplicity_d10.eq('eligible')).all()
assert (x.n_horizons_evaluated==h.groupby('dataset_id').D_over_mu.nunique().reindex(x.index,fill_value=0)).all()
assert (x.has_all_8_horizons==x.n_horizons_evaluated.eq(8)).all()
assert (x.status.eq('evaluated')==x.n_horizons_evaluated.ge(4)).all()
assert (e.groupby(F).is_cohort_canonical_rep.sum()==1).all()
assert e[M].is_unique and e.has_local_npz.all()
for mode,threshold,ne,nt in [('primary_0p5_50_20',.005,50,20),('strict_2p0_100_50',.02,100,50)]:
    assert (g['expanded_qual_'+mode]==(g.expanded_candidate_coverage.ge(threshold)&g.expanded_events_scored.ge(ne)&g.expanded_timestamps_scored.ge(nt))).all()
resource=~c.is_external_benchmark
base=c[resource&~c.is_composite_bundle].copy()
assert base.groupby(M)[F].nunique().max()==1
ordered=base.reset_index().sort_values(['events','dataset_id'],ascending=[False,True])
winners=ordered.drop_duplicates(M).set_index('dataset_id')
kept=winners[~(winners[F].isin(['canonical:stackexchange','canonical:amazon-reviews'])&winners.duplicated(F))]
local=base[base.has_local_npz]
c['event_contribution']=kept.events.reindex(c.index).fillna(0).astype(int)
c['mirror_maximum']=c.index.isin(winners.index)
c['accounting_reason']=np.select([c.is_external_benchmark,c.is_composite_bundle,c.events.isna(),~c.mirror_maximum,~c.index.isin(kept.index),c.events.eq(0)],
    ['External corpus','Composite bundle','Count unavailable','Mirror or alternative view','Overlapping platform slices','No recorded events'],default='Included')
c['in_event_inventory']=c.event_contribution.gt(0)
c['archive_id']=[uid('X' if ext else 'A',p) for ext,p in zip(c.is_external_benchmark,c.repository)]
c['license_id']=[uid('L',i) for i in c.index]
c['record_id']=c.index
c['mirror_id']=c[M]
c['provenance_label']=c[F]
c['family_id']=c[F].where(~c.is_composite_bundle)
c['scope']=np.where(resource,'Resource','External')
c['domain']=c.canonical_domain
c['source_page']=string(v.source_page.reindex(c.index))
c.loc['ibl:neuropixels-brainwide','source_page']='https://docs.internationalbrainlab.org/notebooks_external/2025_data_release_brainwidemap.html'
c.loc['google:surface-code-d29','source_page']='https://zenodo.org/records/13273331'
c['study_url']=v.study_url
c['source_doi']=string(v.doi.reindex(c.index))
c['doi']=c.source_doi
c['publication_doi']=''
c['dataset_doi']=''
for d,row in c.iterrows():
    doi=row.doi
    if doi.startswith(('10.1038/','10.1098/')):c.loc[d,'publication_doi']=link(doi)
    if doi.startswith(('10.5061/','10.5281/','10.4121/','10.6084/','10.13026/','10.15468/','10.24432/','10.5066/')):c.loc[d,'dataset_doi']=link(doi)
    if d.startswith('sociopatterns:'):c.loc[d,'publication_doi']=link(SOC.get(d.split(':')[1],''))
    if d=='rescan:euppollnet':c.loc[d,'publication_doi']=link('10.1111/geb.70000')
    num=re.search(r'zenodo.org/records/(\d+)',row.source_page)
    if num and not c.loc[d,'dataset_doi']:c.loc[d,'dataset_doi']=link('10.5281/zenodo.'+num[1])
c.loc[c.repository=='Zenodo ORBITAAL','dataset_doi']=link('10.5281/zenodo.12581515')
c.loc['rescan:euppollnet','dataset_doi']=link('10.5281/zenodo.15183272')
c.loc['github:pam2025-multi-carrier-5g','publication_doi']=link('10.1007/978-3-031-85960-1_19')
c.loc['ivs:vlbi-2025','publication_doi']=link('10.1007/s00190-016-0950-5')
c['source_doi']=c.source_doi.map(link)
c['description']=v.description
c['description']=c.description.fillna(c.title)
c.loc[c.description.str.contains('^Adds |^The audit|candidate|excellent|must be frozen|should |fallback|confirm usable|compare study|priority|requires inspection|require semantic|pending|revisit|optional observational|pipeline|can be used to|before analysis',case=False),'description']=c.title
c.loc[c.index.str.startswith('noaa:goes-glm:'),'description']='GOES-R Geostationary Lightning Mapper Level 2 lightning detection events, groups and flashes.'
c['description']=c.description.str.replace('frozen ','',case=False,regex=False)
c.loc[c.index.str.startswith('rescan:')|c.description.str.contains('should expand|rebuild|pipeline|before ingestion|priority gap|candidate for|parser|to download|to verify|before inclusion',case=False),'description']=c.title
c['description']=c.description.str.replace(r';\s*',', ',regex=True)
c['anonymized_shard_relpath']=string(v.anonymized_shard_relpath.reindex(c.index))
c['has_public_metrics']=c.index.isin(v.index[v.feature_events.notna()])
c['license_spdx']=string(v.license_spdx.reindex(c.index))
c['release_bundle']=v.zenodo_bundle.where(v.anonymized_shard_relpath.notna()).str.replace('atlas_v1_shards_','',regex=False).str.replace('.zip','',regex=False)
c['node_definition']=''
c['event_definition']=v.temporal_representation
c['weight_mean']=v.weight_mean
c['attributes']=''
for key in ['directed','bipartite','time_unit','temporal_resolution','group_status','timestamp_status','group_order_mean','citation_status']:
    c[key]=v[key]
c['declared_terms']=v.license
for d,row in c.iterrows():
    spec=None
    if row.repository=='Open University':spec=('Student and learning resource','Student–resource activity on a day','Daily click count')
    if d.startswith('konect:edit-'):spec=('Editor and page','Page edit','')
    if d.startswith('sociopatterns:') and row.anonymized_shard_relpath and not row.is_composite_bundle:
        spec=('Tracked participant or animal','Proximity contact','')
    if d=='lanl:cyber1':spec=('Computer or account as defined by the selected log','Cybersecurity log entry','')
    if d.startswith('dryad:local-global-competition:') and 'six-person cohort' in row.description:spec=('Experimental participant','Interaction in an indirect reciprocity experiment','')
    if d in {'sociopatterns:contacts-in-a-workplace','sociopatterns:test','sociopatterns:sfhh-conference-data-set'}:
        spec=('Participant in the original data','Proximity contact','Published array has inconsistent time and node columns. Do not analyse before repair.')
    if d.startswith('ibl:'):spec=('Recorded neural unit','Spike','')
    if d.startswith('defi:'):spec=('Liquidity pool','Token swap','')
    if spec:c.loc[d,['node_definition','event_definition','attributes']]=spec
rights=pd.DataFrame([assess(d,row) for d,row in c.iterrows()]).set_index('record_id',drop=False)
for a in 'license_name access_status raw_data_redistribution harmonized_data_redistribution derived_statistics_redistribution included_in_public_event_bundle'.split():c[a]=rights[a]
catalogue=col(c,'record_id title archive_id family_id domain scope description citation citation_status source_page study_url source_doi publication_doi dataset_doi node_definition event_definition group_status representation_type directed bipartite attributes weight_mean nodes events duration time_unit temporal_resolution timestamp_status group_order_mean verified_k_max verified_k_ge3_frac mirror_id provenance_label is_composite_bundle is_primary_family_rep mirror_maximum in_event_inventory event_contribution accounting_reason in_processed_archive has_local_npz license_id declared_terms license_name access_status raw_data_redistribution harmonized_data_redistribution derived_statistics_redistribution included_in_public_event_bundle release_bundle')
catalogue.rename(columns={'has_local_npz':'array_available','is_primary_family_rep':'label_representative'},inplace=True)

catalogue['declared_terms']=rights.release_label
catalogue['interaction_order']=np.select([c.verified_k_ge3_frac.gt(0)&c.verified_k_ge3_frac.lt(1),c.verified_k_ge3_frac.eq(1),c.verified_k_max.eq(2),c.group_status.eq('pairwise_or_bipartite')],['Mixed orders','Higher order','Pairwise','Pairwise or bipartite'],default='Unspecified')
# A provider label may refer to an aggregation rather than to a single institution.
hosts={'KONECT':'KONECT','SNAP':'Stanford University','Open University':'The Open University',
 'UCI Machine Learning Repository':'University of California, Irvine','PhysioNet':'PhysioNet',
 'ANEEL Open Data':'Agência Nacional de Energia Elétrica','UCDP conflict events':'Uppsala University',
 'LANL Cyber':'Los Alamos National Laboratory','Network Repository':'Network Repository',
 'SocioPatterns':'SocioPatterns','DataSF / San Francisco Fire Department':'City and County of San Francisco'}
home={'KONECT':'http://konect.cc/','SNAP':'https://snap.stanford.edu/data/','Network Repository':'https://networkrepository.com/',
      'SocioPatterns':'https://sociopatterns.org/datasets','PhysioNet':'https://physionet.org/','Open University':'https://research.stem.open.ac.uk/ouanalyse/dataset/'}
ar=[]
for a,sub in c.groupby('archive_id'):
    p=sub.repository.iloc[0]
    lic=rights.loc[sub.index]
    portals=sorted({urlsplit(u).netloc for u in sub.source_page if u})
    host=hosts.get(p,'')
    if len(portals)==1 and not host:host={'zenodo.org':'Zenodo','figshare.com':'Figshare','datadryad.org':'Dryad'}.get(portals[0],'')
    terms='https://datadryad.org/stash/terms' if p.startswith('Dryad') else home.get('SocioPatterns','') if p=='SocioPatterns' else ''
    ar.append(dict(archive_id=a,archive_name=p,scope=sub.scope.iloc[0],record_count=len(sub),
        domains=unique(sub.domain),coverage=unique(sub.subdomain).replace('_',' '),host=host,
        archive_url=home.get(p,'https://'+portals[0]+'/' if len(portals)==1 and portals[0] not in ['doi.org','github.com'] else ''),
        example_source=sub.source_page.iloc[0],example_title=sub.title.iloc[0],
        associated_publication=sub.citation.iloc[0] if len(sub)==1 and sub.publication_doi.iloc[0] else '',
        publication_doi=sub.publication_doi.iloc[0] if len(sub)==1 else '',
        dataset_doi=sub.dataset_doi.iloc[0] if len(sub)==1 else '',
        recommended_citation=sub.citation.iloc[0] if len(sub)==1 else 'Cite the original entries listed in 02_Complete_Catalogue.',
        archive_terms='CC0 policy for deposited data' if p.startswith('Dryad') else ('Terms vary by entry' if p=='SocioPatterns' else 'Check the individual source'),
        archive_terms_url=terms,access_status=unique(lic.access_status),
        dataset_terms='Mixed' if lic.license_name.nunique()>1 else 'Check each entry',
        event_bundle_records=int(lic.included_in_public_event_bundle.sum())))
archives=pd.DataFrame(ar).sort_values(['scope','archive_name'],ascending=[False,True])
for provider,ref,policy,url in [
    ('KONECT','J. Kunegis (2013). KONECT – The Koblenz Network Collection. WWW Companion, 1343–1350.','Project citation. Check the original source for data rights.','https://www.konect.cc/about/'),
    ('Network Repository','R. A. Rossi and N. K. Ahmed (2015). The Network Data Repository with Interactive Graph Analytics and Visualization. AAAI.','CC BY-SA for the repository database. Check each constituent source.','https://networkrepository.com/policy.php')]:
    mask=archives.archive_name.eq(provider)
    archives.loc[mask,['associated_publication','recommended_citation','archive_terms','archive_terms_url']]=[ref,ref,policy,url]
archives.loc[archives.archive_name.eq('KONECT'),['host','archive_url']]=['University of Namur','https://konect.unamur.be/']
# Family-level analyses are not copied to every network as independent results.
family=f[['title','primary_dataset_id','primary_representation','n_catalogued_records','n_processed_shards','n_local_shards','repositories','is_external_benchmark']].copy()
family.insert(0,'family_id',f.index)
family.insert(2,'domain',f.canonical_domain)
family['mirror_units']=c.groupby('family_id')[M].nunique()
family['available_streams']=local.groupby(F)[M].nunique().reindex(f.index,fill_value=0)
family['characterized_networks']=e.groupby(F).size().reindex(f.index,fill_value=0)
family['availability']=m.availability_category
family['structural_eligibility']=m.umap_eligible_169
family['selection_rule']='Representation priority, then verified event count, then record ID'
family['representative_reference']=f.primary_dataset_id.map(c.citation)
family['license_ids']=c.groupby('family_id').license_id.agg(unique)
family['licensing']=rights.assign(family=c.family_id).groupby('family').apply(
    lambda l:'Mixed' if l.license_name.replace('',UNKNOWN).nunique()>1 or (l.license_name.eq('').all() and l.release_label.nunique()>1)
    else (l.license_name.iloc[0] or 'Unresolved'),include_groups=False)
family['event_contribution']=c.groupby('family_id').event_contribution.sum()
family['marginal_fit']=t.best_iet_fit
family['clock_record']=k.dataset_id
family['clock_status']=k.status
clockcols='n_fitted_entities kappa_node_mle_median kappa_node_mle_q25 kappa_node_mle_q75 kappa_node_logstd_median kappa_pooled_raw_mle'.split()
for colname in clockcols:family[colname]=k[colname]
rg=r[r.scored.ge(20)&r.score_degk.notna()].groupby(F).ratio.agg(['min','nunique'])
rgok=rg.index[(rg['min']==0)&(rg['nunique']>=2)]
family['resolved_scales']=rg['nunique']
family['coarsening']=family.index.isin(rgok)
assert (family.mirror_units>=1).all() and family.mirror_units.sum()==510
assert (family.n_catalogued_records==c.groupby('family_id').size().reindex(f.index)).all()
assert (family.characterized_networks.gt(0)==family.structural_eligibility).all()
assert (m.iet_fit_167==family.marginal_fit.isin(['pareto','lognormal','gamma','weibull','exponential']).reindex(m.index)).all()
assert set(k.index)==set(family.index[family.available_streams.gt(0)])
desc=[p for p in e if re.match('^[FI][1-9]_',p) and not p.endswith('_dyads_only') and p!='I5_macro_split_stability']
assert len(desc)==17
net=col(c.loc[e.index],'record_id title family_id domain description mirror_id license_id access_status time_unit temporal_resolution')
net.insert(0,'network_id',e[M])
for a in 'verified_nodes verified_events verified_span verified_k_max verified_k_ge3_frac native_representation nodes events duration mu block_events block_nodes block_mu block_mean_arity block_distinct_timestamps'.split()+desc+'best_iet_fit umap_x umap_y region_k9 region_k8 is_cohort_canonical_rep'.split():
    net[a]=e[a]
net.rename(columns={'nodes':'descriptor_nodes','events':'descriptor_events','duration':'descriptor_duration'},inplace=True)
for a in clockcols:net[a]=k.set_index('dataset_id')[a]
for a in 'sweep_type event_budget max_candidates candidate_coverage events_scored timestamps_scored degk_tb_mean degk_classification'.split():net[a]=g['expanded_'+a]
net['primary_propensity']=g.expanded_qual_primary_0p5_50_20
net['strict_propensity']=g.expanded_qual_strict_2p0_100_50
net['spreading']=sp.status.eq('evaluated')
net['multiplicity']=mu.status.eq('evaluated')
net['four_horizons']=x.n_horizons_evaluated.ge(4)
net['eight_horizons']=x.has_all_8_horizons
net['robustness']=net.index.isin(obs.dataset_id)
assert (net.robustness==e.elig_observation_robustness.eq('eligible')).all()
net['structural']=True
cohorts=['structural','primary_propensity','strict_propensity','multiplicity','spreading','four_horizons','eight_horizons','robustness']
for a in cohorts:
    s=net.loc[net[a]]
    weights=1/s.groupby('family_id').network_id.transform('size')
    assert np.allclose(weights.groupby(s.family_id).sum(),1)
    net[a+'_weight']=weights
ln=col(net,'network_id record_id family_id '+' '.join(cohorts))
ln.insert(0,'unit','Network')
ln['availability']='Local event array'
ln['network_gap_fit']=~e.best_iet_fit.eq('insufficient_data')
ln['propensity_status']=g.expanded_status.replace('scored','Scored below primary thresholds')
ln.loc[ln.primary_propensity,'propensity_status']='Primary thresholds met'
ln.loc[ln.strict_propensity,'propensity_status']='Strict thresholds met'
ln['rank_status']=mu.status
ln['rank_reason']=mu.reason
ln['spreading_status']=sp.status
ln['spreading_reason']=e.reason_spreading_d10_exec
ln['horizon_status']=x.status
ln['horizon_reason']=x.reason
ln['horizons_evaluated']=x.n_horizons_evaluated
ln['evaluated_multiples']=h.groupby('dataset_id').D_over_mu.apply(lambda a:', '.join(str(int(i)) for i in sorted(a)))
ln['robustness_reason']=e.reason_observation_robustness
ln['generalization_group']=e.legacy_vs_new_stratum.replace({'brand_new_canonical_family':'Previously unevaluated family','new_obs_of_legacy_family':'Additional observation of known family','legacy_benchmark_76':'Original matched observation'})
ln['generalization_test']=ln.spreading & e.legacy_vs_new_stratum.eq('brand_new_canonical_family')
lf=col(family,'family_id availability coarsening clock_status')
lf['unit']='Family'
lf['record_id']=f.primary_dataset_id
lf['structural']=family.structural_eligibility
lf['structural_reason']=np.select([lf.structural,~m.local_event_array_176.reindex(f.index),~m.characterized_event_172.reindex(f.index)],
    ['Characterized',lf.availability,'Snapshot or trajectory boundary'],default='Below size or event threshold')
lf['marginal_waiting']=m.iet_fit_167
lf['individual_clock']=family.clock_status.eq('ok')
lf['fit_status']=family.marginal_fit.fillna(lf.structural_reason)
lf['clock_status']=lf.clock_status.fillna(lf.availability)
lf['coarsening_reason']=np.select([lf.coarsening,lf.index.isin(r[F])],['Native plus coarser scale','Insufficient qualifying scales'],default='No scale series supplied')
elig=pd.concat([ln,lf],ignore_index=True)
assert int(base.loc[base.is_primary_family_rep,'verified_events'].sum())==3568340372
assert int(base.events.sum()+c.loc[c.is_composite_bundle,'events'].sum())==7470416255
assert int(winners.events.sum())==4784276270 and int(kept.events.sum())==4701913086
assert set(c.loc[resource,F]) & set(c.loc[~resource,F])=={'ibl:neuropixels-brainwide'}
assert all(q.index.is_unique for q in [c,e,f,g,m,v,t,k,sp,mu,x])
assert e.loc[ln.generalization_test,'canonical_family_id'].nunique()==67
net=net.drop(columns='structural')
print('Network counts',[(a,int(ln[a].sum()),ln.loc[ln[a],'family_id'].nunique()) for a in cohorts])
print('Rights',rights.verification_status.value_counts().to_dict(),rights.loc[rights.included_in_public_event_bundle].distribution_decision.value_counts().to_dict())
print('Before exclusions',len(base),len(winners),len(kept),len(rgok),family.available_streams.sum())
tables=[archives,catalogue,family,net,elig,rights]
names=['00_Overview','01_Source_Archives','02_Complete_Catalogue','03_Source_Families','04_Characterized_Networks','05_Analysis_Eligibility','06_Licences_and_Permissions','07_Data_Dictionary']
def export():
    for name,df in zip(names[1:],tables):
        assert df.columns.is_unique and df.iloc[:,0].notna().all()
        assert (df.astype(str).apply(lambda x:x.str.len().max())<32767).all()
        df.to_csv(name[3:].lower()+'.csv',index=False,encoding='utf8',lineterminator='\n',float_format='%.15g')
from dictionary import dictionary
tables.append(dictionary(names,tables))
export()
