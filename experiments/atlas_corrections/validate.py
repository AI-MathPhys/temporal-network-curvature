"""Check v1.3 public aggregates and optional completed reconstruction receipts."""
from pathlib import Path
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data"
C = DATA / "atlas_consolidated"
S = ROOT / "supplementary_data_1"
DOC = ROOT / "docs/atlas_v1.3"

def read(folder, stem):
    return pd.read_csv(folder/(stem+".csv"), low_memory=False, float_precision="round_trip")

def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    coverage = read(DOC, "EVENT_COVERAGE")
    total = 5818356287
    assert len(coverage)==1541 and coverage.record_id.is_unique
    assert coverage.deposited_elapsed_contribution.sum()==2577453259
    assert coverage.provider_elapsed_contribution.sum()==3240903028
    assert coverage.physical_file_rows.sum()==2986844084
    assert (coverage.deposited_elapsed_contribution + coverage.provider_elapsed_contribution == coverage.verified_elapsed_contribution).all()
    assert coverage.verified_elapsed_contribution.sum()==total
    for folder in (S, DATA/"atlas_expansion"):
        assert read(folder,"inventory").nonredundant.tolist()==[4701806327,total,6032923685]
    cat = read(S,"complete_catalogue").set_index("record_id")
    assert cat.event_contribution.sum()==total
    for fld in ["deposited","provider"]:
        expected=coverage.set_index("record_id")[fld+"_elapsed_contribution"]
        np.testing.assert_array_equal(cat["v13_"+fld+"_events"],expected.loc[cat.index])
    k="rescan:mangal-repository"
    assert (cat.at[k,"events"],cat.at[k,"reviewed_events"],cat.at[k,"reviewed_nodes"])==(145989,131843,8860)
    net=read(S,"characterized_networks").set_index("network_id")
    assert len(net)==387 and net.family_id.nunique()==174
    assert net.spreading.sum()==354 and net.loc[net.spreading,"family_id"].nunique()==154
    for record,resolution in [(k,60.),("nyctlc:trip-records",1.),("rescan:globi-repository",1.),
                              ("citibike:trip-histories",.001),("rescan:zenodo-bluesky-v3",60.)]:
        assert net.at[record,"temporal_resolution"]==cat.at[record,"temporal_resolution"]==resolution
    assert net.at[k,"verified_span"]==3665482200 and net.at[k,"block_events"]==131462
    assert net.at[k,"region_k9"]==2 and net.primary_propensity.sum()==177
    assert read(C,"ordering").n.sum()==2093
    grid=read(C,"trajectory_grid")
    assert len(grid)==2025 and grid[grid.dataset_id==k].D_over_mu.sort_values().tolist()==[1,2,5,10,20,50]
    assert grid[grid.has_all_8_horizons].dataset_id.nunique()==73
    assert read(C,"crossing_detection").common_n.eq(114).all()
    obs=read(C/"figure_inputs","network_panels").set_index("network_id").loc[net.index]
    np.testing.assert_allclose(obs[["umap_x","umap_y","region_k9"]],net[["umap_x","umap_y","region_k9"]])
    assert np.isclose(obs.at[k,"delta_mc"],0.8641768695869378)
    assert obs.at[k,"lower"]<0<obs.at[k,"upper"]
    assert (obs.certified_sign.abs()==1).sum()==69
    p=read(DATA/"atlas_coverage","classifications").query("uncertainty=='timestamp'").set_index("panel")
    assert (p.loc[["original","rolling"],"multiplicative"]*100).round(1).tolist()==[66.3,73.9]
    x=obs.dropna(subset=["delta_mc"])
    for pred,expected in [("delta_2hop",.808),("delta_sandwich_mid",.975),("delta_dmp",.978)]:
        r=np.cov(x[pred],x.delta_mc,aweights=x.spreading_weight)
        assert round(r[0,1]/np.sqrt(r[0,0]*r[1,1]),3)==expected
    print("Inventory, cohorts, clocks, prediction, intervals and UMAP agree")
    if (DOC/"verification.csv").is_file():
        receipt=read(DOC,"verification")
        assert len(receipt)==310 and receipt.record_id.is_unique
        assert receipt.inputs_verified.sum()==6889
        assert (receipt.expected_events==receipt.tested_events).all()
        np.testing.assert_allclose(receipt.tested_span,receipt.historical_span,rtol=1e-8,atol=1e-6)
        subset=read(DOC,"reconstruction_17")
        assert len(subset)==17 and subset.tested_events.sum()==2844987228
        assert set(subset.record_id)==set(receipt.query("replay_version=='1.3'").record_id)
        print("Reconstruction receipts verified")

if __name__=="__main__":
    main()
