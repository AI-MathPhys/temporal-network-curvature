"""Read-only semantic checks on the public annex plus its private reconstruction."""
import re,sys,json,hashlib
from pathlib import Path
import numpy as np
import pandas as pd
from combine import ID,FAM,KEY,frozen,primary,save,load

root,out=map(Path,sys.argv[1:])
def read(name):
    return pd.read_parquet(out/(name+".parquet"))

old=frozen("spreading")
rec=read("recovered")
done=read("completed_spreading")
expanded=read("expanded_primary")
new=read("new_spreading")
el=read("new_eligibility")
cov=read("refit_geometry")
assert len(cov)==387 and cov[FAM].nunique()==174 and cov[ID].is_unique
assert set(expanded[ID])<=set(cov[ID])
assert primary(old).shape[0]==341
assert (len(primary(done)),primary(done)[FAM].nunique())==(348,149)
assert (len(expanded),expanded[FAM].nunique())==(354,154)
assert not expanded[ID].duplicated().any() and not new.duplicated(KEY).any()
assert (primary(done).native_representation=="native_higher_order").sum()==40
assert (expanded.native_representation=="native_higher_order").sum()==40
assert len(rec)==41 and len(primary(rec))==7
assert set(map(tuple,rec[KEY].values))==set(map(tuple,old[old.status.eq("computationally_unresolved")][KEY].values))
fixed=old.status.ne("computationally_unresolved")
pd.testing.assert_frame_equal(old.loc[fixed],done.loc[fixed,old.columns],check_dtype=False,check_exact=True)
for d in [rec,new[new.status=="evaluated"]]:
    assert d.all_checks_pass.eq(True).all()
    np.testing.assert_allclose(np.log(d.N_mc_shuf/d.N_mc_orig),d.delta_mc,atol=1e-12)
    np.testing.assert_allclose(d.S_cone-d.B_tree,d.delta_2hop,atol=1e-12)
    assert d.delta_lo.le(d.delta_hi+1e-12).all()
    assert np.array_equal(d.certified_sign,np.where(d.delta_lo>0,1,np.where(d.delta_hi<0,-1,0)))
assert len(new)==45 and len(new[new.status=="evaluated"])==42
assert len(read("new_multiplicity"))==len(read("new_horizon_ladder_curves"))==58
assert read("new_horizon_ladder_curves").all_checks_pass.eq(True).all()
assert read("numerical_audit").stable_error.max()<1e-10
assert read("numerical_audit").validated_kernels.sum()==2436
assert read("alternative_references").preserves_node_activity_counts.eq(True).all()
assert read("alternative_references").preserves_global_timestamps.eq(True).all()
assert len(read("source_hashes"))==1450
assert set(read("sources").record_id)==set(read("source_hashes").record_id)
assert read("audit_spotchecks").observations.tolist()==[64]*6
links=read("audit_chains").iloc[0]
assert links.calls==links.linked+links.ambiguous+links.missing_parent+links.roots
assert links.calls==read("audit_arrays").set_index("stream").loc["alibaba","events"]
assert len(read("kernel_parity"))==12
assert read("quantum_detectors").backwards.sum()==0
assert read("audit_arrays").events.sum()==read("event_streams").events.sum()
assert read("inventory").nonredundant.tolist()==[4701820473,5818370433,6032937831]
assert len(read("solana_instructions"))==2
assert len(read("large_stream_blocks"))==42
assert len(read("refit_residual_mechanisms"))==354
for m,v in [("M5_exact_2hop_paramfree","delta_2hop"),("M7_dmp_paramfree","delta_dmp")]:
    benchmark=read("refit_residual_cv_benchmark")
    metrics=read("accuracy")
    expected=metrics.loc[(metrics.panel=="expanded")&(metrics.predictor==v),"family_mae"].iloc[0]
    assert np.allclose(benchmark.loc[benchmark.model==m,"famw_mae"],expected)
sources=[]
for path in sorted((root/"results").glob("*/input.sha256")):
    sources.append(dict(input_file=path.parent.name+".npz",sha256=path.read_text()))
save(pd.DataFrame(sources),out,"recovery_inputs")
for p in out.rglob("*"):
    if p.is_dir():continue
    assert p.suffix in (".json",".csv",".parquet",".md",".pdf",".png",".txt"),p
    if p.suffix in (".md",".json",".csv",".txt"):
        assert not re.search(r"([A-Za-z]:\\Users\\|/Users/|/home/|BEGIN [A-Z ]*PRIVATE KEY|[?&](token|password)=)",p.read_text(encoding="utf8"),re.I),p
    if p.suffix==".csv":
        d=pd.read_csv(p,low_memory=False)
        q=pd.read_parquet(p.with_suffix(".parquet"))
        assert d.shape==q.shape and d.columns.equals(q.columns),p
        for key in q.select_dtypes(include=["number"]):
            assert np.allclose(d[key],q[key],equal_nan=True),(p,key)
        assert not set(q.columns)&{"addr","addr1","addr2","traceid","rpcid","orderid","job_id","machine_id","user_id","path_bytes"}
print("Passed",len(list(out.glob("*.csv"))),"table pairs, frozen row equality, input and cohort checks.")
