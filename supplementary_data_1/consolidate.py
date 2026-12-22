"""Prepare intermediate inputs for the clock and coverage steps in an isolated checkout."""
import hashlib, sys, zipfile
from pathlib import Path
import numpy as np
import pandas as pd

here = Path(__file__).resolve().parent
if Path.cwd() != here:
    sys.exit("Run this command in supplementary_data_1.")
pub = here.parent/'data'/'atlas_expansion'
tr = here.parent/'experiments'/'trajectory_robustness'
if len(sys.argv) == 3:
    pub, tr = map(Path, sys.argv[1:])
elif len(sys.argv) != 1:
    sys.exit("Usage: python consolidate.py [EXPANSION TRAJECTORY]")
snapshot = here/'inputs'/'review_tables.zip'
assert hashlib.sha256(snapshot.read_bytes()).hexdigest() == "ab04af406f58da05420784ab6a7cf45e7ec9d80774fac173a9d4f0bb7a56d576"
def old(f):
    name = f + '.csv'
    with zipfile.ZipFile(snapshot) as archive:
        if name in archive.namelist():
            with archive.open(name) as stream:
                return pd.read_csv(stream, low_memory=False)
    return pd.read_csv(here/name, low_memory=False)
def read(f):return pd.read_parquet(pub/(f+'.parquet'))
def trajectory(f):return pd.read_csv(tr/(f+'.csv'))
def setrow(frame,idx,**vals):
    for k,v in vals.items():
        assert k in frame and idx in frame.index,(k,idx)
        frame.at[idx,k]=v
archives=old("source_archives").set_index("archive_id",drop=False).astype(object)
cat=old("complete_catalogue").set_index("record_id",drop=False).astype(object)
fam=old("source_families").set_index("family_id",drop=False).astype(object)
lic=old("licences_and_permissions").set_index("record_id",drop=False).astype(object)
nt=old("characterized_networks")
# The review snapshot predates the repaired swarm decoder. Use the verified analysis stream.
swarm="dryad:byzantine-robot-swarm"
row=nt.loc[nt.record_id==swarm].squeeze()
assert row.verified_events==row.descriptor_events==147018 and row.verified_nodes==840
setrow(cat,swarm,events=row.verified_events,nodes=row.verified_nodes,duration=row.descriptor_duration,
    event_contribution=row.verified_events,reviewed_events=row.verified_events,reviewed_nodes=row.verified_nodes,
    temporal_resolution=0.001,group_order_mean=368389/147018)
nt.loc[nt.record_id==swarm,"temporal_resolution"]=0.001
elig=old("analysis_eligibility")
elo=elig[elig.unit=="Network"].set_index('record_id')
ef=elig[elig.unit=="Family"].set_index('family_id',drop=False).astype(object)
reg=trajectory("atlas_registry")
assert set(reg.link_to_catalogue)<=set(cat.index)
for row in reg.itertuples():
    if row.source in ('prc','states'):continue
    i=row.record_id
    setrow(lic,i,candidate_terms=row.terms,candidate_action=row.public_material,review_sheet="16_Trajectory_Sources",
        license_evidence_url=row.source_url,verification_notes=row.reason,verification_date='2026-12-19')
    setrow(cat,i,accounting_reason=row.atlas_role+" (sheet 16)",representation_type=row.atlas_role)
    fid=cat.at[i,'family_id']
    setrow(fam,fid,availability=row.atlas_role,primary_representation=row.atlas_role)
    setrow(ef,fid,availability=row.atlas_role,structural_reason=row.reason,fit_status="Outside main panel",clock_status="Outside main panel")
for r in old("credit_changes").itertuples():
    i=r.dataset_id
    bundle={'CC0-1.0':'cc0_public_domain','CC-BY-4.0':'cc_by_4','CC-BY-NC-SA-3.0':'cc_by_nc_sa_3_noncommercial','NOASSERTION':None}[r.source_tag]
    for table in [cat,lic]:
        setrow(table,i,included_in_public_event_bundle=r.redistribution=='included')
    setrow(cat,i,release_bundle=bundle)
    setrow(lic,i,distribution_decision="Withheld" if not bundle else "Included under revised terms",
           distribution_decision_rationale=r.reason if not bundle else "See revision and source credit in sheet 10",required_attribution=r.credit)
assert cat.included_in_public_event_bundle.sum()==133
for r in old("import_audit").query("action=='repaired'").itertuples():
    setrow(cat,r.dataset_id,nodes=r.nodes)
school="sociopatterns:high-school-dynamic-contact-networks"
setrow(cat,school,duration=None,description="Independent clocks for 2011 and 2012. Node counts are summed across years.",time_unit="seconds")
streams=read("event_streams").query("counted").set_index("record_id")
for i,r in streams.iterrows():
    setrow(cat,i,domain=cat.at[i,'reviewed_domain'],time_unit="seconds",temporal_resolution=1/r.ticks_per_second,
        representation_type="dyadic_stream",timestamp_status="Observed",in_processed_archive=True,array_available=True,
        nodes=cat.at[i,'reviewed_nodes'],events=int(r.events),duration=r.duration_s,verified_k_max=2,verified_k_ge3_frac=0,
        event_definition=r.unit,event_contribution=int(r.events),accounting_reason="Included",in_event_inventory=True)
setrow(cat,'rescan:figshare-solana',accounting_reason="Slot series only (sheet 15)",time_unit="slot",representation_type="Ordered SOL transfers")
inventory=read("inventory")
assert cat.event_contribution.sum()==inventory.loc[inventory.panel=="elapsed_time_additions","nonredundant"].item()==5818370433
inventory.to_csv("inventory.csv",index=False,lineterminator="\n")
for i,g in cat.groupby("archive_id"):
    setrow(archives,i,event_bundle_records=int(g.included_in_public_event_bundle.sum()),domains=' | '.join(sorted(set(g.domain.dropna()))))
geo=read('refit_geometry').set_index('dataset_id')
extra=read('new_eligibility').query('is_reference_view').set_index('dataset_id')
clock=read('clocks').set_index('dataset_id')
prop=read('propensity_selected').set_index('dataset_id')
cross=read('new_crossovers').set_index('dataset_id')
curves=read('new_horizon_ladder_curves')
rank=read('new_multiplicity').query("D_over_mu==10").set_index("dataset_id")
sp=read('expanded_primary').set_index('dataset_id')
cohorts="structural primary_propensity strict_propensity multiplicity spreading four_horizons eight_horizons robustness".split()
nets=[]; flags=[];old_recovered=old("recovery").query("is_primary").dataset_id
for i,g in geo.iterrows():
    rec=school if i.startswith(school+":") else i
    if i in extra.index:
        v=extra.loc[i]; p=prop.loc[i]; x=cross.loc[i]; m=rank.loc[i]; k=clock.loc[i]
        n={key:cat.at[rec,key] for key in nt.columns if key in cat}
        for fields in (v,k,p):
            for col in nt.columns.intersection(fields.index):n[col]=fields[col]
        span=streams.at[i,"duration_s"] if i in streams.index else (v.block_duration if rec==school else cat.at[rec,"duration"])
        n.update(network_id=i,record_id=rec,domain=g.canonical_domain,family_id=g.canonical_family_id,
              title=cat.at[rec,"title"]+(" "+i[-4:] if rec==school else ""),
              verified_nodes=v.primary_nodes_full,verified_events=v.source_events,verified_span=span,verified_k_max=2,verified_k_ge3_frac=0,
              descriptor_nodes=v.nodes,descriptor_events=v.events,descriptor_duration=v.duration,
              is_cohort_canonical_rep=v.stream!="school2012",primary_propensity=p.qual_primary_0p5_50_20,strict_propensity=p.qual_strict_2p0_100_50,
              multiplicity=m.status=="evaluated",four_horizons=x.n_horizons_evaluated>=4,eight_horizons=x.has_all_8_horizons,
              robustness=v.elig_observation_robustness=='eligible')
        tag="Expansion holdout" if v.panel=="new" else "Corrected historical input"
        l=dict(unit="Network",availability="Local event array",network_gap_fit=v.best_iet_fit!="insufficient_data",
          propensity_status="Strict thresholds met" if n["strict_propensity"] else "Primary thresholds met" if n["primary_propensity"] else p.status,
          rank_status=m.status,rank_reason=m.reason,horizon_status=x.status,horizon_reason=x.reason,horizons_evaluated=x.n_horizons_evaluated,
          evaluated_multiples=", ".join(str(int(a)) for a in sorted(curves.loc[curves.dataset_id==i,"D_over_mu"])),
          robustness_reason=v.reason_observation_robustness,generalization_group=tag,generalization_test=v.panel=="new")
        if n['is_cohort_canonical_rep']:
            fid=n['family_id']
            setrow(fam,fid,domain=g.canonical_domain,primary_representation="dyadic_stream",availability="local_processed_event_array",
                   available_streams=2 if rec==school else 1,n_processed_shards=2 if rec==school else 1,n_local_shards=2 if rec==school else 1,
                   marginal_fit=v.best_iet_fit,clock_record=i,clock_status=k.status,
                   **{col:k[col] for col in k.index.intersection(fam.columns) if col.startswith(('kappa_','n_fitted'))})
            setrow(ef,fid,availability="local_processed_event_array",structural_reason="Characterized",clock_status=k.status,
                 marginal_waiting=l["network_gap_fit"],fit_status=v.best_iet_fit,individual_clock=k.status=="ok",
                 coarsening=False,coarsening_reason="No updated scale series")
            setrow(fam,fid,coarsening=False,resolved_scales=None)
    else:
        n=nt.loc[nt.record_id==i].iloc[0].to_dict();l=elo.loc[i].to_dict()
    n.update(umap_x=g.refit_x,umap_y=g.refit_y,region_k9=g.leiden_k9,region_k8=g.leiden_k8,spreading=i in sp.index,structural=True)
    if n["spreading"]:l.update(spreading_status="evaluated",spreading_reason="ok")
    if i in set(old_recovered):l.update(generalization_group="Recovered primary",generalization_test=False)
    l.update({col:n[col] for col in cohorts+['network_id','record_id','family_id']})
    nets.append(n);flags.append(l)
net=pd.DataFrame(nets)
assert net.network_id.is_unique and len(net)==387
for col in cohorts:
    d=net.loc[net[col].eq(True)]
    net[col+'_weight']=1/d.groupby('family_id').network_id.transform('size')
    if col not in ('four_horizons','eight_horizons'):print(col,len(d),d.family_id.nunique())
for fid in fam.index:
    num=int((net.family_id==fid).sum())
    setrow(fam,fid,characterized_networks=num,structural_eligibility=num>0,event_contribution=int(cat.loc[cat.family_id==fid,"event_contribution"].sum()))
    setrow(ef,fid,structural=num>0)
assert set(net.loc[net.spreading].apply(lambda r:r.network_id if r.record_id==school else r.record_id,axis=1))==set(sp.index)
assert net.primary_propensity.sum()==177 and net.strict_propensity.sum()==125
el=pd.concat([pd.DataFrame(flags),ef.reset_index(drop=True)],ignore_index=True)[elig.columns]
assert len(el)==676 and not el.spreading_status.eq("computationally_unresolved").any()
rules={"fish":("5 cm","6 cm for 0.2 s","0.5 s","seconds",120),
 "cells":("25 µm","30 µm for two samples","Two samples","minutes",120),
 "particles":("40 µm","48 µm for two samples","Two samples","frames",50),
 "prc":("25 km and 2000 ft vertical","See proximity protocol","30 s elapsed","seconds",3600),
 "flights":("First reception","Single event","Distinct airports and positive span","seconds",3600)}
dirs={"fish":"results/fish","cells":"results/cells","flights":"results/flights","particles":"particles/results","prc":"proximity/results"}
settings=[];controls=[];forecast=[]
for source,(enter,exit_rule,persist,unit,width) in rules.items():
    path=dirs[source]
    d=trajectory(path+'/sensitivity')
    d.insert(0,'source',source);d.insert(2,'window_unit',unit)
    controls.append(d)
    q=d[(d.width==width)&(d.view=="primary")].iloc[0]
    settings.append([source,enter,exit_rule,persist,width,unit,q.events,q.occupied,q.events-q.occupied,path+'/sensitivity.csv'])
    if source in ('fish','cells'):
        a=trajectory(path+'/motion')
        a.insert(0,'source',source);forecast.append(a)
a=trajectory("particles/results/forecast").rename(columns={'reference':'reference_mse','baseline':'reference','estimate':'mse','files':'units','contrast':'relative_reduction'})
a['source']='particles';a['groups']=a.units
forecast.append(a)
air=trajectory('airport/airport_spreading')[['D_over_mu','p','status','reason','delta_mc','delta_mc_se','delta_2hop','delta_midpoint','delta_dmp','delta_lo','delta_hi','certified_sign','all_checks_pass']]
sheets={"16_Trajectory_Sources":reg,"17_Encounter_Reconstruction":pd.DataFrame(settings,columns="source entry exit_rule confirmation width window_unit events occupied repeats result_file".split()),
 "18_Observation_Sensitivity":pd.concat(controls,ignore_index=True),"19_Behavioural_Validation":pd.concat(forecast,ignore_index=True),"20_Airport_Check":air}
assert len(sheets['18_Observation_Sensitivity'])==144
defs={"source":"Companion stream key linked to sheet 16.","record_id":"Source identifier, including the separately released PRC sample.","link_to_catalogue":"Common provenance link to the resource catalogue.","quantity":"Source-specific count. Never summed across units.","entry":"Primary entry criterion or event clock.","exit_rule":"Primary separation criterion.","confirmation":"Persistence required to accept an onset.","width":"Length of a complete analysis window.","events":"Onsets or route events in complete windows.","occupied":"Distinct occupied pair-windows.","repeats":"Events beyond the first within each occupied pair-window.","view":"Single rule change relative to primary. See source protocol.","distance":"Maximum absolute difference in rank tails from primary.","efficiency":"Mean response per event for a single hit at probability 0.2.","single_hit_total":"Expected total single-hit response.","order":"Ordering of the rank-tail curves versus primary.","units":"Recordings or days contributing to this summary.","capacity":"Clipping rank attaining the largest gap.","capacity_gap":"Signed change in clipped response at that rank.","model":"Forecast with the indicated additional information.","reference":"Baseline predictor for this comparison.","mse":"Mean held-out squared prediction error.","reference_mse":"Reference prediction error.","relative_reduction":"One minus the model error divided by reference error. Positive favours the model.","p025":"Lower endpoint of the 95% resampling interval.","p975":"Upper endpoint of the 95% resampling interval.","D_over_mu":"Horizon in mean positive node gaps.","p":"Per-contact transmission probability.","delta_mc":"Log simulated reference reach divided by native reach.","delta_mc_se":"Monte Carlo standard error of the log contrast.","delta_dmp":"Temporal dynamic message passing estimate.","delta_lo":"Lower endpoint of the model interval.","delta_hi":"Upper endpoint of the model interval.","certified_sign":"1 or −1 for a guaranteed sign, zero if the interval includes zero."}
dictionary=old('data_dictionary')
rows=[]
for title,table in sheets.items():
    for col in table:
        t=table[col]
        kind='Flag' if t.dropna().isin([True,False]).all() and col=='all_checks_pass' else 'Integer' if pd.api.types.is_integer_dtype(t) else 'Number' if pd.api.types.is_numeric_dtype(t) else 'Text'
        rows.append([title,col,defs.get(col,col.replace('_',' ').capitalize()+" for this analysis. See the linked protocol."),kind,'See source and window units',kind,'Unavailable or inapplicable','','Supplement F'])
dictionary=pd.concat([dictionary,pd.DataFrame(rows,columns=dictionary.columns)],ignore_index=True)
from coverage_tables import integrate, describe
coverage=integrate(pub.parent/'atlas_coverage',net,el)
dictionary=pd.concat([dictionary,describe(coverage,dictionary.columns)],ignore_index=True)
sheets.update(coverage)
for prefix,data in [(1,archives),(2,cat),(3,fam),(4,net[nt.columns]),(5,el),(6,lic),(7,dictionary)]:
    sheets[next(k for k in dictionary.sheet_name if k.startswith(f"{prefix:02}_"))]=data
for title,table in sheets.items():
    spec=dictionary[dictionary.sheet_name==title]
    assert list(spec.column_name)==list(table.columns),title
    table=table.copy()
    for k in spec.itertuples():
        if k.data_type=='Integer':table[k.column_name]=pd.to_numeric(table[k.column_name]).astype("Int64")
    table.to_csv(title[3:].lower()+'.csv',index=False,lineterminator="\n")
    print(title,len(table))
