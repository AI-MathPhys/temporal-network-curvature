"""Versioned supplement. Run after the frozen pipeline and the expansion build."""
import csv,sys
from pathlib import Path
import pandas as pd
import numpy as np
folder,upload=map(Path,sys.argv[1:3])
partial="--partial" in sys.argv
def read(name):
    return pd.read_csv(folder/(name+".csv"),low_memory=False)
def prior(name):
    return pd.read_csv(name+".csv",low_memory=False)
cat=prior("complete_catalogue")
lic=prior("licences_and_permissions")
source=read("sources")
checks=read("new_eligibility")
sp=read("new_spreading")
recovered=read("recovered")
completed=read("completed_spreading")
audit=pd.read_csv(upload/"IMPORT_AUDIT.csv")
credits=pd.read_csv(upload/"SOURCE_CREDITS.csv")
assert cat.record_id.is_unique and len(cat)==1541
assert len(lic)==1541 and len(audit)==22 and len(credits)==27
assert set(source.record_id)<=set(cat.record_id)
dictionary=prior("data_dictionary")
dictionary=dictionary[dictionary.sheet_name.str[:2].astype(int)<=7]
fields=[]

def write(name,df,defs):
    assert list(df.columns)==list(defs),(name,list(df.columns))
    df=df.copy()
    for c,(desc,typ,unit) in defs.items():
        if typ=="Integer":df[c]=df[c].astype("Int64")
        fields.append([name,c,desc,typ,unit,{"Flag":"True or False","Integer":"Integer","Number":"Real"} .get(typ,"Text or identifier"),
                       "Not measured or not applicable","","Expansion review"])
    df.to_csv(name[3:].lower()+".csv",index=False,lineterminator="\n")

def t(s):return s,"Text","Not applicable"
def i(s,u="Events"):return s,"Integer",u
def f(s):return s,"Flag","Indicator"
def n(s,u="Natural log ratio"):return s,"Number",u
iddef=t("Join to record_id in the frozen catalogue.")
sid=t("Unique observation key. School years retain separate clocks.")
fam=t("Unit used for family weighting and resampling.")
delta=n("Log of mean simulated reach after shuffling divided by native reach. Positive means native suppression.")
source=source.merge(cat[["record_id","license_id","archive_id","family_id"]],on="record_id",validate="1:1")
source["array_policy"]="No event arrays in the expansion annex"
write("08_Source_Review",source,{
 "record_id":iddef,"archive":t("Source collection."),"release":t("Exact release or observation window."),
 "credit":t("Credit the provider and cited study."),"access":t("Retrieval page or DOI."),
 "terms":t("Provider terms checked during expansion."),"evidence":t("Source of the terms or technical evidence."),
 "decision":t("Conservative release decision and credit requirements."),"interpretation":t("Meaning of the measured records."),
 "license_id":t("Join to the complete licence register."),"archive_id":t("Source archive identifier."),"family_id":fam,
 "array_policy":t("Treatment of the new event-level data.")})
write("09_Import_Audit",audit,{
 "dataset_id":iddef,"action":t("Whether the common importer required repair."),"source_rule":t("Interpretation checked against the upstream file."),
 "events":i("Source events after applying selection rules."),"old_nodes":i("Former identifier count.","Nodes"),
 "nodes":i("Corrected nodes. School years contribute separately.","Nodes"),"streams":i("Number of streams after correction.","Streams"),
 "comparison":t("Independent sequence check.")})
write("10_Credit_Changes",credits,{
 "dataset_id":iddef,"previous_tag":t("Label recorded during the source audit."),"source_tag":t("Reviewed source terms."),"evidence":t("Supporting primary evidence."),
 "credit":t("Required or recommended attribution."),"license_url":t("Applicable licence text when identified."),
 "redistribution":t("Inclusion decision for the release candidate."),"reason":t("Reason for restriction where applicable.")})
cols=["dataset_id","canonical_family_id","D_over_mu","p","is_primary","status","delta_mc","delta_mc_se","delta_2hop","delta_midpoint","delta_dmp","certified_sign","all_checks_pass"]
assert not recovered.duplicated(["dataset_id","D_over_mu","p"]).any()
preds={"dataset_id":sid,"canonical_family_id":fam,"D_over_mu":n("Propagation horizon divided by the empirical clock.","Dimensionless"),
 "p":n("Pairwise transmission probability.","Probability"),"is_primary":f("Horizon 10 and probability 0.20."),"status":t("Evaluation status."),
 "delta_mc":delta,"delta_mc_se":n("Standard error propagated from the two simulation arms."),
 "delta_2hop":n("Exact two-hop log prediction."),"delta_midpoint":n("Centre of the deterministic log interval."),
 "delta_dmp":n("Temporal dynamic message passing prediction."),"certified_sign":i("Minus one for acceleration, zero for unresolved and one for suppression.","Sign"),
 "all_checks_pass":f("All original consistency checks passed.")}
write("11_Recovery",recovered[cols],preds)
write("12_Expansion",sp[["panel","stream"]+cols+["reason"]],{"panel":t("New family, alternate observation or correction."),"stream":t("Short observation label."),**preds,"reason":t("Reason for an ineligible or missing condition.")})
new=checks.merge(read("clocks")[["dataset_id","n_fitted_entities","kappa_node_mle_median"]],on="dataset_id",how="left",validate="1:1")
new=new.merge(read("new_group_propensity")[["dataset_id","qual_primary_0p5_50_20","degk_classification"]],on="dataset_id",how="left",validate="1:1")
new.loc[~new.qual_primary_0p5_50_20.eq(True),"degk_classification"]="Insufficient support"
priority=read("propensity_selected")[["dataset_id","sweep_type","qual_primary_0p5_50_20","degk_classification"]].rename(columns={"qual_primary_0p5_50_20":"priority_qualified","degk_classification":"priority_class"})
new=new.merge(priority,on="dataset_id",how="left",validate="1:1")
new.loc[~new.priority_qualified.eq(True),"priority_class"]="Insufficient support"
items={"dataset_id":sid,"canonical_family_id":fam,"canonical_domain":t("Domain for the analysis. MAWI measures Internet traffic."),
 "panel":t("New family, alternate observation or correction."),"is_reference_view":f("Included once in the expanded comparison."),
 "source_events":i("Events in the reconstructed stream. Exclude alternate views when summing."),
 "block_events":i("Analysed events in the contiguous block."),"block_nodes":i("Active nodes in the block.","Nodes"),
 "block_frac_tied_events":n("Fraction of tied events in the block.","Proportion"),
 "n_horizons_eligible":i("Horizon count passing the span test.","Horizons"),
 "n_fitted_entities":i("Entities with a fitted individual clock.","Entities"),
 "kappa_node_mle_median":n("Median fitted Weibull shape.","Dimensionless"),
 "qual_primary_0p5_50_20":f("Baseline meets the primary propensity evidence threshold."),"degk_classification":t("Held-out 150k baseline propensity class."),
 "sweep_type":t("First available condition on the predetermined expanded ladder."),
 "priority_qualified":f("Priority condition meets the primary evidence threshold."),"priority_class":t("Held-out degree-matched priority classification.")}
write("13_Observations",new[list(items)],items)
accuracy=read("accuracy")
items={"panel":t("Frozen and candidate cohorts are kept separate."),"predictor":t("Prediction method. Ridge baselines use training data only."),
 "networks":i("Number of scored observations.","Observations"),"families":i("Number of represented families.","Families"),
 "family_mae":n("Mean absolute prediction error with equal weight per family."),"mae_low":n("Lower bootstrap percentile, shown for five or more families."),
 "mae_high":n("Upper bootstrap percentile, shown for five or more families."),"weighted_r":n("Family-weighted Pearson correlation.","Correlation"),
 "certified":i("Nonzero deterministic certificates.","Observations"),"family_coverage":n("Family-weighted share with certified direction.","Proportion")}
write("14_Accuracy",accuracy[list(items)],items)
assert len(checks[checks.panel=="new"])==(5 if not partial else len(checks[checks.panel=="new"]))
if not partial:
    assert len(recovered)==41 and len(recovered[recovered.is_primary])==7 and len(checks)==9
    assert len(completed[completed.is_primary & completed.status.eq("evaluated")])==348
    assert sp[sp.status=="evaluated"].all_checks_pass.eq(True).all()
if (folder/"inventory.csv").exists():
    inv=read("inventory")
    write("15_Inventory",inv,{
      "panel":t("Frozen first, then additional elapsed-time observations, then an optional separate slot-indexed inventory."),
      "records":i("Resource records including the composite. External benchmarks excluded.","Records"),
      "with_counts":i("Resources with reported event counts.","Records"),
      "raw_catalogue":i("Sum of available resource counts before mirror removal."),
      "mirror_deduplicated":i("One largest observation per mirror identifier."),
      "nonredundant":i("Mirror totals after consolidating overlapping Amazon and Stack Exchange slices."),
      "contributing_records":i("Records contributing positive event counts.","Records"),
      "contributing_families":i("Distinct families among contributors.","Families")})
    counts=read("audit_arrays").set_index("stream")
    catalogue=cat.set_index("record_id")
    catalogue["reviewed_events"]=catalogue.events
    catalogue["reviewed_nodes"]=catalogue.nodes
    catalogue["reviewed_domain"]=catalogue.domain
    for _,r in audit.query("action=='repaired'").iterrows():
        catalogue.loc[r.dataset_id,["reviewed_events","reviewed_nodes"]]=[r.events,r.nodes]
    for _,r in checks.query("panel=='new'").iterrows():
        catalogue.loc[r.dataset_id,["reviewed_events","reviewed_nodes","reviewed_domain"]]=[r.source_events,counts.loc[r.stream,"active_nodes"],r.canonical_domain]
    catalogue.loc["rescan:figshare-solana",["reviewed_events","reviewed_nodes"]]=[214567398,58766579]
    catalogue=catalogue.reset_index()
    reviewed=lic.set_index("record_id")
    reviewed["candidate_terms"]=reviewed.license_name
    reviewed["candidate_action"]=reviewed.distribution_decision
    reviewed["review_sheet"]="06"
    for _,r in credits.iterrows():
        reviewed.loc[r.dataset_id,["candidate_terms","candidate_action","review_sheet"]]=[r.source_tag,r.redistribution,"10"]
    for _,r in source.iterrows():
        reviewed.loc[r.record_id,["candidate_terms","candidate_action","review_sheet"]]=[r.terms,r.decision,"08"]
    assert len(reviewed)==1541 and len(catalogue)==1541
    for table,frame,extra in [
        ("02_Complete_Catalogue",catalogue,{"reviewed_events":i("Candidate count including successful Solana transfers indexed by slot."),
         "reviewed_nodes":i("Revised node count where available. School clocks separate.","Nodes"),
         "reviewed_domain":t("Reviewed source domain.")}),
        ("06_Licences_and_Permissions",reviewed.reset_index(),{"candidate_terms":t("Reviewed terms where available. Unreviewed records keep the historical designation."),
         "candidate_action":t("Candidate release treatment. See the review sheet for details."),
         "review_sheet":t("Sheet with the applicable decision and credit.")})]:
        dictionary=dictionary[~(dictionary.sheet_name.eq(table)&dictionary.column_name.isin(extra))]
        for c,(desc,typ,unit) in extra.items():
            if typ=="Integer":frame[c]=frame[c].astype("Int64")
            fields.append([table,c,desc,typ,unit,typ,"Unreported or not applicable","","Expansion review"])
        file=Path(table[3:].lower()+".csv")
        with file.open(encoding="utf8",newline="") as h:old=list(csv.reader(h))
        width=next((i for i,c in enumerate(old[0]) if c in extra),len(old[0]))
        assert [r[0] for r in old[1:]]==list(frame[old[0][0]])
        with file.open("w",encoding="utf8",newline="") as h:
            w=csv.writer(h,lineterminator="\n")
            w.writerow(old[0][:width]+list(extra))
            for row,values in zip(old[1:],frame[list(extra)].itertuples(index=False,name=None),strict=True):
                w.writerow(row[:width]+["" if pd.isna(v) else v for v in values])
dictionary=pd.concat([dictionary,pd.DataFrame(fields,columns=dictionary.columns)],ignore_index=True)
dictionary=dictionary.sort_values("sheet_name",kind="stable")
dictionary.to_csv("data_dictionary.csv",index=False,lineterminator="\n")
print("Added fields",len(fields))
