"""Build the independent test panels first. Never write to the frozen tables."""
import argparse,json,sys
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.preprocessing import StandardScaler
from sklearn.neighbors import KNeighborsClassifier
from scipy.cluster.hierarchy import fcluster
from scipy.stats import spearmanr
from sklearn.metrics import adjusted_rand_score
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"theory_benchmarks"))
from evaluate import DOMAINS,audit
import exp_atlas381_stage6_residuals as model
FROZEN=HERE.parents[1]/"data"
FAM="canonical_family_id"
ID="dataset_id"
KEY=[ID,"D_over_mu","p"]
CORRECT=["snap:act-mooc","sociopatterns:high-school-dynamic-contact-networks"]
kv={"multiplicity":("multiplicity","ordering_bootstrap"),"propensity":("group_propensity","group_propensity_sensitivity"),
    "ladder":("crossovers","horizon_ladder_curves")}
names=["google","nasdaq","ripe","mawi","mawi_flow","alibaba","mooc","school2011","school2012"]


def save(df,out,name):
    assert not df.columns.duplicated().any()
    df=df.reset_index(drop=True)
    df.to_csv(out/(name+".csv"),index=False,lineterminator="\n")
    df.to_parquet(out/(name+".parquet"),index=False,compression="zstd")


def load(p):
    return json.loads(p.read_bytes())


def frozen(name):
    return pd.read_csv(FROZEN/("atlas381_"+name+".csv"),low_memory=False)


def enrich(df):
    df=df.copy()
    for k in ("orig","shuf"):
        df["reach_mid_"+k]=(df["N2_exact_"+k]+df["N_ub_tight_"+k])/2
        df["frontier_"+k]=df["U_"+k]/df["N2_exact_"+k]
    df["delta_lo"]=np.log(df.N2_exact_shuf/df.N_ub_tight_orig)
    df["delta_hi"]=np.log(df.N_ub_tight_shuf/df.N2_exact_orig)
    df["delta_midpoint"]=(df.delta_lo+df.delta_hi)/2
    for key in ("2hop","dmp","cap4","midpoint"):
        df["residual_"+key]=df.delta_mc-df["delta_"+key]
    return df


def primary(df):
    return df.loc[df.is_primary.eq(True)&df.status.eq("evaluated")].copy()


def panels(root,out,partial):
    rows={"eligibility":[],"observation_robustness":[],"spreading":[]}
    profiles=[]
    tails=[]
    numerical=[]
    def read_result(p):
        r=load(p)
        for method,(calls,sec,peak) in r.pop("profile",{}).items():
            profiles.append({**{k:r[k] for k in KEY},"method":method,"calls":calls,
                        "seconds":sec,"process_high_water_bytes":peak})
        return r
    recovery=pd.DataFrame([read_result(p) for p in sorted((root/"results").glob("*/*.json"))])
    recovery=recovery[recovery.status.eq("evaluated")].copy()
    orig=frozen("spreading")
    keys=orig[orig.status=="computationally_unresolved"][KEY]
    assert len(keys)==41 and len(recovery.merge(keys,on=KEY,validate="1:1"))==len(recovery)
    assert recovery.all_checks_pass.eq(True).all()
    if not partial:
        assert len(recovery)==41 and len(primary(recovery))==7
    save(enrich(recovery),out,"recovered")
    complete=orig.set_index(KEY)
    r=recovery.set_index(KEY)
    complete.loc[r.index,r.columns.intersection(complete.columns)]=r[r.columns.intersection(complete.columns)]
    complete=complete.reset_index()
    assert len(primary(orig))==341 and len(primary(complete))==341+len(primary(r.reset_index()))
    save(enrich(complete),out,"completed_spreading")
    orig_e=frozen("eligibility")
    assert len(orig_e)==381
    for name in names:
        p=root/"expanded"/"analysis"/name
        if partial and not (p/"robustness.json").exists():
            continue
        meta=load(root/"expanded"/"arrays"/(name+".json"))
        row={**load(p/"features.json"),**load(p/"eligibility.json"),**load(p/"qualifications.json")}
        assert row["char_status"]=="ok"
        source="correction" if row[FAM] in CORRECT else "alternate" if name=="mawi_flow" else "new"
        row.update(panel=source,stream=name,source_events=meta["events"],is_reference_view=name!="mawi_flow")
        checkfile=root/"expanded/checks/arrays.csv"
        if checkfile.is_file() and source!="correction":
            row["primary_nodes_full"]=int(pd.read_csv(checkfile).set_index("stream").loc[name,"active_nodes"])
        rows["eligibility"].append(row)
        rows["spreading"].extend(read_result(f) for f in sorted(p.glob("D*.json")))
        for k,cols in kv.items():
            data=load(p/("full_grid.json" if k=="multiplicity" and (p/"full_grid.json").exists() else k+".json"))
            if k=="multiplicity" and (p/"tails.json").exists():
                stable=load(p/"tails.json")
                for before,after in zip(data[0],stable[0],strict=True):
                    if before["status"]!="evaluated":continue
                    h=before["D_over_mu"]
                    assert after["D_over_mu"]==h and before["ordering_regime"]==after["ordering_regime"]
                    fields=[k for k in after if k.startswith("d_eta_") and "clip_" not in k]
                    assert len(fields)==42
                    assert all(before[field]==after[field] for field in fields)
                    numerical.append(dict(stream=name,D_over_mu=h,validated_kernels=len(fields),
                           original_error=before["abel_max_abs_err"],stable_error=after["abel_max_abs_err"]))
                    tails.append(pd.read_csv(p/f"spectrum_{int(h)}.csv").assign(stream=name,D_over_mu=h,dataset_id=before[ID]))
                data=stable
            for c,x in zip(cols,data,strict=True):
                rows.setdefault(c,[]).extend(x if isinstance(x,list) else [x])
        rows["observation_robustness"].extend(load(p/"robustness.json"))
    tables={k:pd.DataFrame(v) for k,v in rows.items()}
    el=tables["eligibility"]
    el["canonical_domain"]=el.stream.map(DOMAINS)
    assert not set(el.query("panel=='new'")[FAM])&set(orig_e[FAM])
    # Nearest-neighbour transfer is a projection. Never refit during external testing.
    geo=np.load(FROZEN/"atlas381_frozen_geometry.npz",allow_pickle=True)
    E=orig_e.set_index(ID).loc[geo[ID]]
    scaler=StandardScaler().fit(E[audit.I_COLS])
    assert np.allclose(scaler.transform(E[audit.I_COLS]),geo["X_std"],atol=1e-6)
    for k in ["region_k9","region_k8"]:
        el[k]=model.assign_oos_regions_weighted_knn(geo["X_std"],geo[k],scaler.transform(el[audit.I_COLS]),k=15)
    for k,df in tables.items():
        if k!="eligibility":
            for col in ["canonical_domain","region_k9","region_k8","panel","stream","is_reference_view"]:
                df[col]=df[ID].map(el.set_index(ID)[col])
        if k=="spreading":
            df=tables[k]=enrich(df)
        save(df,out,"new_"+k)
    if tails:
        save(pd.concat(tails,ignore_index=True),out,"rank_spectra")
        save(pd.DataFrame(numerical),out,"numerical_audit")
    save(pd.DataFrame(profiles),out,"runtime")
    return orig_e,orig,complete,tables


def external(elig,old,combined,tables,out):
    train=primary(old)
    te=primary(combined)
    te=te[~te[ID].isin(train[ID])].assign(panel="recovered")
    te=pd.concat([te,primary(tables["spreading"])],ignore_index=True)
    # Exclude repaired observations from holdout because their predecessors were used for training.
    te=te[te.panel!="correction"].copy()
    x=pd.concat([elig,tables["eligibility"]]).drop_duplicates(ID).set_index(ID)
    wt=1/train.groupby(FAM)[ID].transform("size").to_numpy()
    for label,cols in [("structure",model.I_COLS),("timing",model.F_COLS),("size",[])]:
        def feats(frame):
            return (x.loc[frame[ID],cols].to_numpy(float) if cols else np.log10(frame[["block_nodes"]].to_numpy(float)))
        te["ridge_"+label]=model._fit_predict_ridge(feats(train),train.delta_mc.to_numpy(),feats(te),wt)
    te["ridge_regions"]=model._fit_predict_regions_m4(x.loc[train[ID],model.I_COLS].to_numpy(float),
              train.delta_mc.to_numpy(),x.loc[te[ID],model.I_COLS].to_numpy(float),wt,model.SEED)
    def m6(frame):
        a=frame.reset_index(drop=True)
        o,s=a.N2_exact_orig,a.N2_exact_shuf
        scale=a.block_nodes.clip(lower=2)
        cols=[a.delta_2hop,a.delta_cap4-a.delta_2hop]
        for u,v in [(a.U_orig/o,a.U_shuf/s),(a.g2_exact_orig/a.g1_orig.clip(lower=1e-6),
                                             a.g2_exact_shuf/a.g1_shuf.clip(lower=1e-6))]:
            cols.extend([np.log10(np.maximum(u,v)+1e-4),np.log1p(v)-np.log1p(u)])
        ro=np.log(a.N2_tree_orig.clip(lower=1)/o)
        rs=np.log(a.N2_tree_shuf.clip(lower=1)/s)
        cols.extend([np.log10(np.maximum(a.g3_tree_orig/o,a.g3_tree_shuf/s)+1e-4),.5*(ro+rs),rs-ro,
            np.log10((np.maximum(o,s)/scale).clip(lower=1e-6)),(s-o)/scale,np.log10(scale)])
        raw=x.loc[a[ID],["I1_macro_modulation","I4_hub_dominance","I5_tie_recurrence","I7_partner_heterogeneity",
                         "F1_simultaneity","F5_lag1_autocorr","F6_renewal_defect"]]
        return np.column_stack([*cols,raw.to_numpy(float)])
    te["ridge_mechanistic"]=te.delta_2hop+model._fit_predict_ridge(m6(train),
            (train.delta_mc-train.delta_2hop).to_numpy(),m6(te),wt)
    te["training_family_seen"]=te[FAM].isin(train[FAM])
    save(enrich(te),out,"external_predictions")
    return te


def stats(old,complete,tables,ext,out):
    ns=primary(tables["spreading"])
    expanded=pd.concat([primary(complete).loc[lambda d:~d[ID].isin(CORRECT)],ns[ns.is_reference_view]],ignore_index=True)
    cohorts={"frozen":primary(old),"recovered":ext[ext.panel=="recovered"],"completed":primary(complete),
             "new_families":ext[ext.panel=="new"],"alternate_views":ext[ext.panel=="alternate"],
             "new_all_views":ext[ext.panel.isin(["new","alternate"])],"corrections":ns[ns.panel=="correction"],
             "expanded":expanded,"expanded_higher_order":expanded[expanded.native_representation=="native_higher_order"],
             "expanded_dyadic":expanded[expanded.native_representation=="native_dyadic"]}
    records=[]
    for name,df in cohorts.items():
        df=enrich(df)
        for key in ["delta_1hop","delta_tree","delta_unsat","delta_2hop","delta_g3","delta_uncap","delta_cap4",
                    "delta_dmp","delta_midpoint","ridge_timing","ridge_structure","ridge_size","ridge_regions","ridge_mechanistic"]:
            if key not in df:continue
            d=df.dropna(subset=[key,"delta_mc"]).copy()
            if d.empty:continue
            x=d[key].to_numpy(float)
            y=d.delta_mc.to_numpy(float)
            err=x-y
            temp=pd.DataFrame({"err":abs(err),"square":err**2,"bias":err,"covered":(d.certified_sign!=0).astype(float),
                 "agreement":np.where(abs(y)>.02,(x>0)==(y>0),np.nan),"family":d[FAM]})
            g=temp.groupby("family").mean()
            w=1/temp.groupby("family").family.transform("size").to_numpy()
            lo=hi=np.nan
            if len(g)>=5:
                lo,hi=np.quantile(np.random.default_rng(20261212).choice(g.err.to_numpy(),(5000,len(g))).mean(axis=1),[.025,.975])
            records.append(dict(panel=name,predictor=key,networks=len(d),families=len(g),family_mae=g.err.mean(),
               mae_low=lo,mae_high=hi,rmse=np.sqrt(g.square.mean()),bias=g.bias.mean(),
               weighted_r=np.cov(x,y,aweights=w,ddof=0)[0,1]/np.sqrt(np.prod(np.diag(np.cov(x,y,aweights=w,ddof=0)))) if len(g)>2 and min(np.std(x),np.std(y))>1e-12 else np.nan,
               network_mae=abs(err).mean(),certified=int(d.certified_sign.ne(0).sum()),family_coverage=g.covered.mean(),
               family_sign_agreement=g.agreement.mean(),n_sign=int((abs(y)>.02).sum())))
    save(pd.DataFrame(records),out,"accuracy")
    save(enrich(expanded),out,"expanded_primary")
    return expanded


def refit(e,sp,root,out):
    work=root/"refit"/"data"
    work.mkdir(parents=True,exist_ok=True)
    e.to_csv(work/"atlas381_eligibility.csv",index=False)
    sp.to_csv(work/"atlas381_spreading.csv",index=False)
    model.REPO_ROOT=work.parent
    sys.argv=[sys.argv[0]]
    model.main()
    for name in ("residual_mechanisms","residual_cv_benchmark"):
        save(pd.read_csv(work/("atlas381_"+name+".csv")),out,"refit_"+name)


def geometry(e,out):
    import umap
    from sklearn.preprocessing import StandardScaler
    X=StandardScaler().fit_transform(e[audit.I_COLS])
    for algo in ["leiden","louvain"]:
        C,Z,_,_=audit.run_consensus_clustering(X,ks=audit.K_GRID,resolutions=audit.RES_GRID,
            n_seeds=audit.N_SEEDS_CONS,base_seed=audit.SEED,graph_type="umap_fuzzy",algorithm=algo)
        for k in (8,9):
            labels=fcluster(Z,t=k,criterion="maxclust")
            e[f"{algo}_k{k}"]=labels
            e[f"{algo}_margin_k{k}"]=audit.compute_consensus_margins(C,labels)
        print(algo,flush=True)
    coords=umap.UMAP(n_neighbors=25,min_dist=.1,metric="euclidean",init="spectral",random_state=2026,n_jobs=1).fit_transform(X)
    e["refit_x"],e["refit_y"]=coords.T
    save(e[[ID,FAM,"canonical_domain","refit_x","refit_y"]+[c for c in e if c.startswith(("leiden_","louvain_"))]],out,"refit_geometry")
    print("ARI",adjusted_rand_score(e.leiden_k9,e.louvain_k9))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("root",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--partial",action="store_true")
    ap.add_argument("--geometry",action="store_true")
    ap.add_argument("--refit",action="store_true")
    opt=ap.parse_args()
    root,out=opt.root.resolve(),opt.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    e,old,complete,tables=panels(root,out,opt.partial)
    test=external(e,old,complete,tables,out)
    expanded=stats(old,complete,tables,test,out)
    add=tables["eligibility"]
    cols=[c for c in e if all(k not in c.lower() for k in ["path","local_","filename"])]
    big=pd.concat([e[~e[ID].isin(CORRECT)][cols],add[add.is_reference_view]],ignore_index=True)
    assert big[ID].is_unique
    print("Structural",len(big),big[FAM].nunique(),"primary",len(expanded),expanded[FAM].nunique(),flush=True)
    if opt.geometry:geometry(big,out)
    if opt.refit:refit(big,expanded,root,out)
