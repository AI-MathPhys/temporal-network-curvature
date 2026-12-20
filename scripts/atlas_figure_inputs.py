"""Prepare editable data for the eight restored figure layouts, without drawing them."""
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import rankdata

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
E = DATA / "atlas_expansion"
C = DATA / "atlas_consolidated"
OUT = C / "figure_inputs"
S = ROOT / "supplementary_data_1"

def read(path, key):
    return pd.read_csv(path / (key + ".csv"), low_memory=False)

def save(table, name):
    OUT.mkdir(exist_ok=True)
    table.to_csv(OUT / (name + ".csv"), index=False, lineterminator="\n")
    print(name, len(table))

def corrected(key):
    old = read(DATA, "atlas381_" + key)
    replace = ["snap:act-mooc", "sociopatterns:high-school-dynamic-contact-networks"]
    new = read(E, "new_" + key)
    return pd.concat([old[~old.dataset_id.isin(replace)], new[new.is_reference_view]], ignore_index=True)

def weighted_rank(x, y, weights):
    ok = x.notna() & y.notna()
    a, b = rankdata(x[ok]), rankdata(y[ok])
    if len(a) < 5 or np.ptp(a) == 0 or np.ptp(b) == 0:
        return np.nan
    cov = np.cov(a, b, aweights=weights[ok])
    return cov[0, 1] / np.sqrt(cov[0, 0]*cov[1, 1])

def main():
    d = read(S, "characterized_networks")
    school = d.record_id.eq("sociopatterns:high-school-dynamic-contact-networks")
    d["dataset_id"] = d.record_id.mask(school, d.network_id)
    keep = ["network_id", "dataset_id", "family_id", "domain", "title", "umap_x", "umap_y",
            "region_k9", "verified_nodes", "descriptor_nodes", "best_iet_fit", "degk_tb_mean",
            "degk_classification", "primary_propensity", "spreading", "spreading_weight"]
    keep += [k for k in d if k[0] in "IF" and k[1:2].isdigit()]
    p = read(E, "refit_residual_mechanisms").copy()
    p["lower"] = np.log(p.N2_exact_shuf / p.N_ub_tight_orig)
    p["upper"] = np.log(p.N_ub_tight_shuf / p.N2_exact_orig)
    p["twohop_residual"] = p.delta_mc - p.delta_2hop
    assert np.allclose((p.lower + p.upper) / 2, p.delta_sandwich_mid)
    assert (p.lower.gt(0).astype(int) - p.upper.lt(0).astype(int)).eq(p.certified_sign).all()
    metrics = ["dataset_id", "delta_mc", "delta_2hop", "delta_cap4", "delta_sandwich_mid",
               "delta_dmp", "twohop_residual", "mech_ho_frontier_max", "mech_finite_sat_2hop",
               "learned_validity_regime", "lower", "upper", "certified_sign"]
    result = d[keep].merge(p[metrics], on="dataset_id", how="left", validate="one_to_one")
    assert len(result) == 387 and result.delta_mc.count() == 354
    assert result.delta_mc.notna().eq(result.spreading).all()
    save(result, "network_panels")
    save(pd.crosstab(d.domain, d.region_k9, margins=True).reset_index(), "region_counts")
    families = read(S, "source_families")
    family = families[families.marginal_fit.isin(["lognormal","pareto","gamma","weibull"])]
    assert len(family) == 172
    save(pd.crosstab(family.domain, family.marginal_fit, margins=True).reset_index(), "fit_counts")
    ext = read(E, "external_predictions")
    test = ext[ext.is_reference_view & ext.stream.isin(["mawi","alibaba","ripe","google","nasdaq"])].copy()
    assert len(test) == 5 and test.is_primary.all()
    for k in ("delta_2hop","delta_cap4","delta_midpoint","delta_dmp"):
        test[k] = (test[k] - test.delta_mc).abs()
        target = read(E,"accuracy").query("panel=='new_families' and predictor==@k")
        assert np.isclose(target.family_mae.item(), test[k].mean())
    save(test[["stream","delta_2hop","delta_cap4","delta_midpoint","delta_dmp"]].rename(
        columns=lambda key: key.replace("delta_", "abs_error_")), "transfer_errors")
    grid = read(C, "trajectory_grid")
    rows = []
    for horizon, part in grid.groupby("D_over_mu"):
        bal = part[part.has_all_8_horizons]
        assert len(bal) == 73 and bal.canonical_family_id.nunique() == 68
        rows.append([horizon, len(part), part.delta_mc.gt(0).sum(), len(bal), bal.delta_mc.gt(0).sum()])
    save(pd.DataFrame(rows, columns=["D_over_mu","available","suppressed","balanced","balanced_suppressed"]), "ladder")
    m = corrected("multiplicity").query("D_over_mu==10 and status=='evaluated'")
    assert len(m) == 354 and m.dL_m1.gt(.02).sum() == 272
    rows = []
    for cohort, subset in [("all", m), ("concentrated", m[m.dL_m1>.02])]:
        for rank in (1,2,5):
            x = subset[f"L_orig_m{rank}"] - subset[f"L_shuf_m{rank}"]
            assert x.notna().all()
            if rank == 1:
                assert np.allclose(x, subset.dL_m1)
            rows.append([cohort, len(x), rank, *x.quantile([.25,.5,.75])])
    save(pd.DataFrame(rows, columns=["cohort","n","rank","q25","median","q75"]), "rank_tails")
    r = corrected("observation_robustness")
    a = r[r.condition.eq("native")].set_index("dataset_id")
    spline = read(C, "adjusted_descriptors")
    rows = []
    for name, group in spline.groupby("condition"):
        b = r[r.condition.eq(name)].set_index("dataset_id")
        x = a.loc[b.index]
        weights = 1/x.groupby("canonical_family_id").canonical_family_id.transform("size")
        values = group.copy()
        values["raw"] = [weighted_rank(x[k], b[k], weights) for k in group.descriptor]
        f = values[values.group.eq("F")]
        i = values[values.group.eq("I")]
        assert len(f) == 8 and len(i) == 9 and len(x) == group.n.iloc[0]
        rows.append([name,len(x),x.canonical_family_id.nunique(),f.raw.median(),i.raw.median(),
                     f.rho.median(),i.rho.median(),i.loc[~i.descriptor.str.startswith(("I8","I9")),"rho"].median()])
    save(pd.DataFrame(rows, columns=["condition","n","families","raw_F","raw_I","adjusted_F","adjusted_I","adjusted_I1_I7"]), "stability")

if __name__ == "__main__":
    main()
