"""Complete missing first-to-last spans for the newly verified records."""
from pathlib import Path
import pandas as pd

ROOT=Path(__file__).resolve().parents[2]
GFW="rescan:global-fishing-watch-events"

def update(receipts):
    spans=receipts.set_index("record_id").tested_span
    assert len(spans)==17 and spans.at[GFW]==31622399
    for name in ["data/atlas381_eligibility","data/atlas_coverage/ledger",
                 "supplementary_data_1/complete_catalogue","supplementary_data_1/characterized_networks"]:
        path=ROOT/(name+".csv")
        t=pd.read_csv(path,low_memory=False,float_precision="round_trip")
        ids=t["record_id" if "record_id" in t else "dataset_id"]
        if "verified_span" in t:
            # Preserve the converted duration for scale-only streams.
            missing=t.verified_span.isna() & ids.isin(spans.index)
            t.loc[missing,"verified_span"]=ids[missing].map(spans)
        if "time_unit" in t:
            t.loc[ids==GFW,"time_unit"]="seconds"
        if name.endswith("complete_catalogue"):
            assert t.loc[ids==GFW,"duration"].item()==31622400
        t.to_csv(path,index=False,lineterminator="\n")

if __name__=="__main__":
    update(pd.read_csv(ROOT/"docs/atlas_v1.3/reconstruction_17.csv"))
