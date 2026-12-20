"""Aggregate eligible rows with equal family weight, retaining all denominators."""
import json,sys
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import spearmanr
from combine import frozen,names,load,save,ID,FAM,CORRECT,enrich,primary


def supplement(base,out,partial):
    tables={"clocks":[],"phase_grid":[],"reinforcement":[],"alternative_references":[]}
    for name in names:
        path=base/"analysis"/name
        for kind,k in [("clocks","clocks"),("phase","phase_grid"),("alternative","alternative_references")]:
            file=path/(kind+".json")
            if not file.exists() and partial:
                continue
            data=load(file)
            if kind=="phase":
                if data is not None:
                    grid,row=data
                    tables["reinforcement"].append(dict(stream=name,**row))
                    tables[k].extend(dict(stream=name,**r) for r in grid)
            elif kind=="clocks":
                data.pop("entity_kappas",None)
                tables[k].append(dict(stream=name,**data))
            else:
                tables[k].extend(dict(stream=name,**r) for r in data)
    blocks=[r for f in base.glob("analysis/*/block_sensitivity.json") for r in load(f)]
    if not partial:
        assert len(blocks)==42
    if blocks:
        tables["large_stream_blocks"]=blocks
    for k,v in tables.items():
        if v:
            save(pd.DataFrame(v),out,k)
    for p in sorted((base/"checks").glob("*.csv")):
        save(pd.read_csv(p),out,"audit_"+p.stem)
    save(pd.read_csv(base/"hashes.csv"),out,"source_hashes")
    save(pd.read_csv(Path(__file__).with_name("sources.csv")),out,"sources")
    save(pd.read_csv(base/"quantum/fidelity.csv"),out,"quantum_fidelity")
    save(pd.read_parquet(base/"quantum/tags.parquet").drop(columns="file").rename_axis("file_index").reset_index(),out,"quantum_detectors")
    sol=[load(p) for p in base.glob("sol_*/validation.json")]
    if sol:save(pd.DataFrame(sol),out,"solana_instructions")
    refresh(out)


def refresh(out):
    """Recalculate pooled summaries from the current component tables."""
    def get(k):
        return pd.read_parquet(out/(k+".parquet"))
    new=get("new_eligibility")
    cat=frozen("eligibility")
    primary_ids=set(new[new.is_reference_view][ID])
    def replace(df,key):
        return pd.concat([df[~df[ID].isin(CORRECT)],get("new_"+key).loc[lambda a:a[ID].isin(primary_ids)]],ignore_index=True)
    gp0=frozen("group_propensity")
    sweep=get("new_group_propensity_sensitivity")
    priority=["budget_1000k_K5000","budget_400k_K5000","cand_cap_5000","baseline_150k_K2000"]
    chosen=sweep[sweep.sweep_type.isin(priority)].copy()
    chosen["priority"]=chosen.sweep_type.map(priority.index)
    chosen=chosen.sort_values("priority").drop_duplicates(ID)
    save(chosen,out,"propensity_selected")
    rows=[]
    def freq(d,field,table,panel):
        sub=d[[field,FAM]].dropna().copy()
        if not len(sub):return
        sub["v"]=1/sub.groupby(FAM)[field].transform("size")
        for c,g in sub.groupby(field):
            rows.append(dict(panel=panel,measure=table,category=str(c),count=len(g),denominator=len(sub),
                families=sub[FAM].nunique(),family_share=g.v.sum()/sub.v.sum()))
    for k,attr in [("eligibility","canonical_domain"),("eligibility","best_iet_fit"),("group_propensity","degk_classification"),
        ("multiplicity","ordering_regime"),("ordering_bootstrap","simul_95_crossing"),("crossovers","obs_regime")]:
        old=frozen(k)
        for panel,d in [("frozen",old),("expanded",replace(old,k)),("additional",get("new_"+k).loc[lambda a:a.panel=="new"])]:
            if k=="group_propensity":
                freq(d[d.qual_strict_2p0_100_50.eq(True)],attr,"propensity_strict",panel)
                d=d[d.qual_primary_0p5_50_20.eq(True)]
            if k=="crossovers":
                d=d[d.status=="evaluated"]
                freq(d[d.has_all_8_horizons.eq(True)],attr,"all_8_regime",panel)
                d=d[d.n_horizons_evaluated>=4]
            if k in ("multiplicity","ordering_bootstrap"):
                if "status" in d:d=d[d.status.eq("evaluated")]
                for h,g in d.groupby("D_over_mu"):
                    freq(g,attr,attr+"_D"+str(int(h)),panel)
                continue
            freq(d,attr,attr,panel)
    exp=gp0[[ID,FAM]+[c for c in gp0 if c.startswith("expanded_")]].copy()
    exp.columns=exp.columns.str.removeprefix("expanded_")
    expanded_gp=pd.concat([exp[~exp[ID].isin(CORRECT)],chosen[chosen.is_reference_view]],ignore_index=True)
    for panel,d in [("frozen",exp),("expanded",expanded_gp),("additional",chosen[chosen.panel=="new"])]:
        for suffix,key in [("primary","qual_primary_0p5_50_20"),("strict","qual_strict_2p0_100_50")]:
            freq(d[d[key].eq(True)],"degk_classification","priority_"+suffix,panel)
    save(pd.DataFrame(rows),out,"frequencies")
    profiles=[]
    for label,d in [("frozen",frozen("observation_robustness")),("expanded",replace(frozen("observation_robustness"),"observation_robustness"))]:
        ref=d[d.condition.eq("native")].set_index(ID)
        for condition,g in d[~d.condition.eq("native")].groupby("condition"):
            a=g.set_index(ID)
            valid=a.index.intersection(ref.index)
            for key in [c for c in d.columns if c.startswith(("I","F")) and c[1:2].isdigit()]+["delta_mc","delta_2hop","delta_cap4","d_eta_r1_p20"]:
                z=pd.DataFrame({"native":ref.loc[valid,key],"operator":a.loc[valid,key],"family":ref.loc[valid,FAM]}).dropna()
                if len(z)<3:continue
                fam=z.groupby("family")[["native","operator"]].mean()
                if fam.nunique().min()<2:continue
                profiles.append(dict(panel=label,condition=condition,measure=key,n=len(z),families=len(fam),
                    rho_of_family_means=spearmanr(fam.native,fam.operator).statistic,
                    median_abs_change=(fam.native-fam.operator).abs().median(),
                    sign_agreement=(np.sign(fam.native)==np.sign(fam.operator)).mean() if key.startswith(("delta_","d_eta")) else np.nan))
    save(pd.DataFrame(profiles),out,"stability")
    spread=get("expanded_primary")
    sensitivity=[]
    for label,g in [("frozen",primary(frozen("spreading"))),("expanded",spread)]:
        for sub,v in [("all",g),("passing",g[g.all_checks_pass.eq(True)])]:
            for k in ("delta_2hop","delta_cap4","delta_dmp"):
                sensitivity.append(dict(panel=label,filter=sub,predictor=k,observations=len(v),families=v[FAM].nunique(),
                      family_mae=(v[k]-v.delta_mc).abs().groupby(v[FAM]).mean().mean()))
    save(pd.DataFrame(sensitivity),out,"check_sensitivity")
    save(get("completed_spreading").query("status=='evaluated' and all_checks_pass==False"),out,"historical_exceptions")
    ho=spread[spread.native_representation.eq("native_higher_order")]
    save(ho[[ID,FAM,"delta_mc","delta_mc_grp_unit","delta_mc_grp_quorum","delta_mc_legacy","delta_dmp","delta_2hop"]],out,"native_order")
    save(new[[ID,FAM,"stream","source_events","block_events","block_nodes","block_dt_min_pos","block_frac_tied_events","block_span_over_mu","n_horizons_eligible","is_reference_view"]],out,"exposure")
    for path in out.glob("*.csv"):
        if not path.with_suffix(".parquet").exists():continue
        df=pd.read_csv(path,low_memory=False)
        pq=pd.read_parquet(path.with_suffix(".parquet"))
        assert df.shape==pq.shape and df.columns.equals(pq.columns),path
        for col in pq.select_dtypes(include=["number"]):
            assert np.allclose(df[col],pq[col],equal_nan=True), (path,col)
    print("checked",len(list(out.glob("*.parquet"))),"pairs")


if __name__=="__main__":
    supplement(Path(sys.argv[1]),Path(sys.argv[2]),"--partial" in sys.argv)
